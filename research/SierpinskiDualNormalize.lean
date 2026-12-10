import SierpinskiDualBounded
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! Recover the Type II parameters from a square denominator product with prescribed multiplier. -/

namespace SierpinskiDualCore

private theorem dvd_root_of_square_dvd {m z w : ℕ} (hm : Squarefree m)
    (hz : 0 < z) (hw : 0 < w) (hd : z ^ 2 ∣ m * w ^ 2) : z ∣ w := by
  apply (Nat.factorization_le_iff_dvd hz.ne' hw.ne').mp
  intro q
  have h := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hz.ne')
    (mul_ne_zero hm.ne_zero (pow_ne_zero 2 hw.ne'))).mpr hd q
  rw [Nat.factorization_mul hm.ne_zero (pow_ne_zero 2 hw.ne'),
    Nat.factorization_pow, Nat.factorization_pow] at h
  simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at h
  have hq := hm.natFactorization_le_one q
  omega

private theorem denominator_dvd_root {p k x y z w : ℕ} (hm : Squarefree (p * k))
    (hz : 0 < z) (hw : 0 < w)
    (h : 5*x*y*z = p*(x*y+x*z+y*z)) (hp : x*y*z = k*w^2) : z ∣ w := by
  apply dvd_root_of_square_dvd hm hz hw
  have hsum : z ∣ p*(x*y+x*z+y*z) := h ▸ dvd_mul_left _ _
  rw [show p*(x*y+x*z+y*z) = p*(x*y)+z*(p*(x+y)) by ring] at hsum
  obtain ⟨d, hd⟩ := (Nat.dvd_add_iff_left (dvd_mul_right z (p*(x+y)))).mpr hsum
  refine ⟨d, ?_⟩
  calc
    (p*k)*w^2 = p*(x*y*z) := by rw [hp]; ring
    _ = (p*(x*y))*z := by ring
    _ = z^2*d := by rw [hd]; ring

private theorem recover_factor {x y z k w a b : ℕ} (hy : 0 < y) (hz : 0 < z)
    (h : x*y*z = k*w^2) (ha : w=z*a) (hb : w=y*b) : k*a*b=x := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hy hz)
  calc
    (y*z)*(k*a*b) = k*((z*a)*(y*b)) := by ring
    _ = k*w^2 := by rw [← ha, ← hb]; ring
    _ = (y*z)*x := by rw [← h]; ring

/-- A decomposition with a denominator smaller than the prime and product k times a square
has the Type II shape, whenever the product of the prime and k is squarefree. -/
theorem parameters_of_square_product {p k x y z w : ℕ}
    (hp : p.Prime) (hp5 : ¬ p ∣ 5) (hm : Squarefree (p*k))
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hxp : x < p)
    (h : 5*x*y*z=p*(x*y+x*z+y*z)) (hprod : x*y*z=k*w^2) :
    ∃ a b c g : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < g ∧
      x=k*a*b ∧ y=p*k*a*c ∧ z=p*k*b*c ∧ 5*k*a*b=p+g ∧ g*c=a+b := by
  have hw : 0 < w := by
    by_contra! hzero
    have := Nat.mul_pos (Nat.mul_pos hx hy) hz
    simp [show w = 0 by omega] at hprod
    omega
  have hk : 0 < k := Nat.pos_of_ne_zero (fun e => hm.ne_zero (by simp [e]))
  have hxprod : y*z*x=k*w^2 := by simpa only [mul_assoc, mul_left_comm, mul_comm] using hprod
  have hyprod : x*z*y=k*w^2 := by simpa only [mul_assoc, mul_left_comm, mul_comm] using hprod
  obtain ⟨a, ha⟩ := denominator_dvd_root hm hz hw h hprod
  obtain ⟨b, hb⟩ := denominator_dvd_root hm hy hw
    (x := x) (y := z) (by simpa only [mul_assoc, mul_left_comm, mul_comm, add_assoc, add_comm, add_left_comm] using h) hyprod
  obtain ⟨s, hs⟩ := denominator_dvd_root hm hx hw
    (x := y) (y := z) (by simpa only [mul_assoc, mul_left_comm, mul_comm, add_assoc, add_comm, add_left_comm] using h) hxprod
  have apos : 0 < a := Nat.pos_of_ne_zero (by rintro rfl; simp at ha; omega)
  have bpos : 0 < b := Nat.pos_of_ne_zero (by rintro rfl; simp at hb; omega)
  have spos : 0 < s := Nat.pos_of_ne_zero (by rintro rfl; simp at hs; omega)
  have X := recover_factor hy hz hprod ha hb
  have Y := recover_factor hx hz (show y*x*z=k*w^2 by simpa only [mul_assoc, mul_comm, mul_left_comm] using hprod) ha hs
  have Z := recover_factor hx hy (show z*x*y=k*w^2 by simpa only [mul_assoc, mul_comm, mul_left_comm] using hprod) hb hs
  have hbal : 5*k*a*b*s=p*(s+a+b) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < k^2*a*b*s by positivity)
    calc
      _ = 5*x*y*z := by rw [← X, ← Y, ← Z]; ring
      _ = p*(x*y+x*z+y*z) := h
      _ = _ := by rw [← X, ← Y, ← Z]; ring
  have pdvd : p ∣ (5*x)*s := by
    rw [← X, show 5*(k*a*b)*s=5*k*a*b*s by ring, hbal]
    exact dvd_mul_right p _
  have ps : p ∣ s := (hp.dvd_mul.mp pdvd).resolve_left (fun H =>
    (hp.dvd_mul.mp H).elim hp5 (fun e => (Nat.le_of_dvd hx e).not_gt hxp))
  obtain ⟨c, hc⟩ := ps
  have cpos : 0 < c := Nat.pos_of_ne_zero (by rintro rfl; simp at hc; omega)
  have rel : (5*k*a*b)*c = p*c+(a+b) := by
    apply Nat.eq_of_mul_eq_mul_left hp.pos
    calc
      _ = (5*k*a*b)*s := by rw [hc]; ring
      _ = p*(s+a+b) := hbal
      _ = _ := by rw [hc]; ring
  have lt : p < 5*k*a*b := Nat.lt_of_mul_lt_mul_right (a := c) (by rw [rel]; omega)
  let g := 5*k*a*b-p
  have gap : 5*k*a*b=p+g := by dsimp [g]; omega
  refine ⟨a,b,c,g,apos,bpos,cpos,Nat.sub_pos_of_lt lt,X.symm,?_,?_,gap,?_⟩
  · rw [← Y,hc]; ring
  · rw [← Z,hc]; ring
  · rw [gap,Nat.add_mul] at rel
    omega

/-- At least one denominator in a positive decomposition of 5/p is smaller than p. -/
private theorem some_denominator_lt {p x y z : ℕ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (h : 5*x*y*z=p*(x*y+x*z+y*z)) : x < p ∨ y < p ∨ z < p := by
  by_contra! hn
  obtain ⟨hxp, hyp, hzp⟩ := hn
  have hxy : p*(x*y) ≤ x*y*z := by
    simpa only [mul_assoc, mul_comm, mul_left_comm] using Nat.mul_le_mul_left (x*y) hzp
  have hxz : p*(x*z) ≤ x*y*z := by
    simpa only [mul_assoc, mul_comm, mul_left_comm] using Nat.mul_le_mul_left (x*z) hyp
  have hyz : p*(y*z) ≤ x*y*z := by
    simpa only [mul_assoc, mul_comm, mul_left_comm] using Nat.mul_le_mul_left (y*z) hxp
  rw [show 5*x*y*z=5*(x*y*z) by ring, Nat.mul_add, Nat.mul_add] at h
  have := Nat.mul_pos (Nat.mul_pos hx hy) hz
  omega

/-- A prescribed square product is equivalent to existence of positive Type II parameters.
Denominators on the left can be supplied in any order. -/
theorem square_product_iff_parameters {p k : ℕ}
    (hp : p.Prime) (hp5 : ¬ p ∣ 5) (hm : Squarefree (p*k)) :
    (∃ x y z w : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
      5*x*y*z=p*(x*y+x*z+y*z) ∧ x*y*z=k*w^2) ↔
    ∃ a b c g : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < g ∧
      5*k*a*b=p+g ∧ g*c=a+b := by
  constructor
  · rintro ⟨x,y,z,w,hx,hy,hz,h,hprod⟩
    have extract {x y z : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hxp : x < p)
        (h : 5*x*y*z=p*(x*y+x*z+y*z)) (hprod : x*y*z=k*w^2) :
        ∃ a b c g : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < g ∧
          5*k*a*b=p+g ∧ g*c=a+b := by
      obtain ⟨a,b,c,g,ha,hb,hc,hg,_,_,_,hgap,hsum⟩ :=
        parameters_of_square_product hp hp5 hm hx hy hz hxp h hprod
      exact ⟨a,b,c,g,ha,hb,hc,hg,hgap,hsum⟩
    rcases some_denominator_lt hx hy hz h with hlt | hlt | hlt
    · exact extract hx hy hz hlt h hprod
    · apply extract hy hx hz hlt <;> first
      | simpa only [mul_assoc, mul_left_comm, mul_comm, add_assoc, add_comm, add_left_comm] using h
      | simpa only [mul_assoc, mul_left_comm, mul_comm] using hprod
    · apply extract hz hy hx hlt <;> first
      | simpa only [mul_assoc, mul_left_comm, mul_comm, add_assoc, add_comm, add_left_comm] using h
      | simpa only [mul_assoc, mul_left_comm, mul_comm] using hprod
  · rintro ⟨a,b,c,g,ha,hb,hc,_,hgap,hsum⟩
    have hk : 0 < k := Nat.pos_of_ne_zero (fun e => hm.ne_zero (by simp [e]))
    obtain ⟨hx,hy,hz,heq,_⟩ := explicit_decomposition hk ha hb hc hp.pos hgap hsum
    exact ⟨k*a*b,p*k*a*c,p*k*b*c,p*k*a*b*c,hx,hy,hz,heq,by ring⟩

/-- The three bounded divisor tests are necessary and sufficient for the prescribed product. -/
theorem square_product_iff_bounded_paired_hit {p k : ℕ}
    (hp : p.Prime) (hp5 : ¬ p ∣ 5) (hm : Squarefree (p*k)) :
    (∃ x y z w : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
      5*x*y*z=p*(x*y+x*z+y*z) ∧ x*y*z=k*w^2) ↔ BoundedPairedHit k p := by
  have hk : 0 < k := Nat.pos_of_ne_zero (fun e => hm.ne_zero (by simp [e]))
  exact (square_product_iff_parameters hp hp5 hm).trans
    (parameters_iff_bounded_paired_hit hk hp.pos)

#print axioms square_product_iff_bounded_paired_hit
#print axioms square_product_iff_parameters

#print axioms parameters_of_square_product

end SierpinskiDualCore
