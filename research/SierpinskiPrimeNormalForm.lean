import FormalConjectures.Wikipedia.SierpinskiEgyptianFractionConjecture
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
The two divisibility cases use the Type I and Type II parametrizations of
Carl Pomerance and Andreas Weingartner, *Exceptions to the Erdős–Straus–Schinzel
conjecture*, Section 2 (https://doi.org/10.1007/s11139-025-01312-2).
-/

namespace SierpinskiPrimeNormalForm

/-- The cross-multiplied equation for a three-term decomposition of (5/p). -/
def Decomposition (p x y z : ℕ) : Prop :=
  5 * x * y * z = p * (y * z + x * z + x * y)

/-- The two divisibility alternatives, with a common divisor of the ratio sum. -/
def NormalForm (p : ℕ) : Prop :=
  ∃ r s k : ℕ, 0 < r ∧ 0 < s ∧ 0 < k ∧ k ∣ r + s ∧
    (5 * r * s ∣ p + k ∨ 5 * r * s ∣ p * k + 1)

theorem decomposition_of_normalForm {p : ℕ} (hp : 0 < p) (hn : NormalForm p) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ Decomposition p x y z := by
  obtain ⟨r, s, k, hr, hs, hk, ⟨h, hsum⟩, hd⟩ := hn
  have hh : 0 < h := by
    by_contra! hzero
    have : h = 0 := by omega
    simp [this] at hsum
    omega
  rcases hd with ⟨w, hw⟩ | ⟨w, hw⟩
  · have hwpos : 0 < w := Nat.pos_of_ne_zero (by
      intro hzero
      simp [hzero] at hw
      omega)
    refine ⟨w * r * s, p * w * h * r, p * w * h * s, by positivity, by positivity, by positivity, ?_⟩
    unfold Decomposition
    calc
      _ = (p * p * w * w * h * h * r * s) * (5 * r * s * w) := by ring
      _ = (p * p * w * w * h * h * r * s) * (p + k) := by rw [hw]
      _ = (p * p * w * w * h * r * s) * (p * h + k * h) := by ring
      _ = (p * p * w * w * h * r * s) * (p * h + (r + s)) := by rw [hsum]
      _ = _ := by ring
  · have hwpos : 0 < w := Nat.pos_of_ne_zero (by
      intro hzero
      simp [hzero] at hw)
    refine ⟨p * w * r * s, w * h * r, w * h * s, by positivity, by positivity, by positivity, ?_⟩
    unfold Decomposition
    calc
      _ = (p * w * w * h * h * r * s) * (5 * r * s * w) := by ring
      _ = (p * w * w * h * h * r * s) * (p * k + 1) := by rw [hw]
      _ = (p * w * w * h * r * s) * (p * (k * h) + h) := by ring
      _ = (p * w * w * h * r * s) * (p * (r + s) + h) := by rw [hsum]
      _ = _ := by ring

private theorem coprime_mul_sum {r s : ℕ} (hrs : Nat.Coprime r s) :
    Nat.Coprime (r * s) (r + s) :=
  (Nat.coprime_self_add_right.mpr hrs).mul_left (Nat.coprime_add_self_right.mpr hrs.symm)

/-- Cancel the common factor and isolate the quotient used in either alternative. -/
private theorem extract_quotient {r s x g a c : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hx : 0 < x) (hcop : Nat.Coprime (r * s) (c * (r + s)))
    (he : 5 * x * g * (r * s) = a * g * (r * s) + x * (c * (r + s))) :
    ∃ w : ℕ, 0 < w ∧ x = r * s * w ∧ 5 * r * s * w * g = a * g + w * (c * (r + s)) ∧ w ∣ a * g := by
  have hd : r * s ∣ x * (c * (r + s)) := by
    apply (Nat.dvd_add_iff_right (dvd_mul_left (r * s) (a * g))).mpr
    rw [← he]
    exact dvd_mul_left (r * s) _
  obtain ⟨w, hw⟩ := hcop.dvd_of_dvd_mul_right hd
  have hwpos : 0 < w := by
    by_contra! hzero
    have : w = 0 := by omega
    simp [hw, this] at hx
  have hred : 5 * r * s * w * g = a * g + w * (c * (r + s)) := by
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < r * s)
    calc
      _ = 5 * x * g * (r * s) := by rw [hw]; ring
      _ = _ := he
      _ = _ := by rw [hw]; ring
  refine ⟨w, hwpos, hw, hred, (Nat.dvd_add_iff_left (dvd_mul_right w (c * (r + s)))).mpr ?_⟩
  rw [← hred]
  exact ⟨5 * r * s * g, by ring⟩

/-- Sorted parameters recover all three denominators, including their common factors. -/
def DenominatorForm (p : ℕ) (ds : List ℕ) : Prop :=
  ∃ w r s k h : ℕ, 0 < w ∧ 0 < r ∧ 0 < s ∧ r ≤ s ∧ 0 < k ∧ 0 < h ∧ r+s=k*h ∧
    ((5*w*r*s=p*k+1 ∧ ds.Perm [p*w*r*s, w*h*r, w*h*s]) ∨
     (5*w*r*s=p+k ∧ ds.Perm [w*r*s, p*w*h*r, p*w*h*s]))

private theorem sort_parameters {p w r s k h : ℕ} {ds : List ℕ}
    (hw : 0<w) (hr : 0<r) (hs : 0<s) (hk : 0<k) (hh : 0<h) (hsum : r+s=k*h)
    (types : (5*w*r*s=p*k+1 ∧ ds.Perm [p*w*r*s,w*h*r,w*h*s]) ∨
      (5*w*r*s=p+k ∧ ds.Perm [w*r*s,p*w*h*r,p*w*h*s])) : DenominatorForm p ds := by
  by_cases hrs : r ≤ s
  · exact ⟨w,r,s,k,h,hw,hr,hs,hrs,hk,hh,hsum,types⟩
  refine ⟨w,s,r,k,h,hw,hs,hr,by omega,hk,hh,by omega,?_⟩
  rw [show 5*w*s*r=5*w*r*s by ring]
  rcases types with ⟨he,hd⟩ | ⟨he,hd⟩
  · refine Or.inl ⟨he,hd.trans ?_⟩
    rw [show p*w*s*r=p*w*r*s by ring]
    exact List.Perm.cons _ (List.Perm.swap _ _ _)
  · refine Or.inr ⟨he,hd.trans ?_⟩
    rw [show w*s*r=w*r*s by ring]
    exact List.Perm.cons _ (List.Perm.swap _ _ _)

private theorem transfer {p : ℕ} {ds es : List ℕ} (hp : ds.Perm es)
    (he : DenominatorForm p es) : DenominatorForm p ds := by
  obtain ⟨w,r,s,k,h,hw,hr,hs,hrs,hk,hh,he,ht⟩ := he
  refine ⟨w,r,s,k,h,hw,hr,hs,hrs,hk,hh,he,?_⟩
  exact ht.imp (fun ⟨eq,perm⟩ => ⟨eq,hp.trans perm⟩) (fun ⟨eq,perm⟩ => ⟨eq,hp.trans perm⟩)

private theorem typeI {p x y z : ℕ} (hp : Nat.Prime p)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hpy : ¬ p ∣ y) (hpz : ¬ p ∣ z)
    (he : Decomposition p (p * x) y z) : DenominatorForm p [p*x,y,z] := by
  obtain ⟨g, r, s, hg, hrs, rfl, rfl⟩ :=
    Nat.exists_coprime' (Nat.gcd_pos_of_pos_left z hy)
  have hr : 0 < r := Nat.pos_of_ne_zero (by rintro rfl; simp at hy)
  have hs : 0 < s := Nat.pos_of_ne_zero (by rintro rfl; simp at hz)
  have hprs : ¬ p ∣ r * s := by
    intro hd
    rcases hp.dvd_mul.mp hd with hd | hd
    · exact hpy (dvd_mul_of_dvd_left hd g)
    · exact hpz (dvd_mul_of_dvd_left hd g)
  have hpg : ¬ p ∣ g := fun hd => hpy (dvd_mul_of_dvd_right hd r)
  have hred : 5 * x * g * (r * s) = 1 * g * (r * s) + x * (p * (r + s)) := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hp.pos hg)
    unfold Decomposition at he
    calc
      _ = 5 * (p * x) * (r * g) * (s * g) := by ring
      _ = _ := he
      _ = _ := by ring
  obtain ⟨w, hw, hxw, hwe, hd⟩ :=
    extract_quotient hr hs hx
      ((hp.coprime_iff_not_dvd.mpr hprs).symm.mul_right (coprime_mul_sum hrs)) hred
  simp only [one_mul] at hwe hd
  obtain ⟨h, hh⟩ := hd
  have hph : ¬ p ∣ h := fun hd => hpg (hh ▸ dvd_mul_of_dvd_right hd w)
  have he' : (5 * r * s * w) * h = h + p * (r + s) := by
    apply Nat.eq_of_mul_eq_mul_left hw
    calc
      _ = 5 * r * s * w * g := by rw [hh]; ring
      _ = _ := hwe
      _ = _ := by rw [hh]; ring
  let t := 5 * r * s * w - 1
  have ht : t + 1 = 5 * r * s * w := by
    have : 0 < 5 * r * s * w := by positivity
    omega
  have hth : t * h = p * (r + s) := by
    calc
      t * h = (t + 1) * h - h := by rw [Nat.add_mul, one_mul]; omega
      _ = p * (r + s) := by rw [ht, he']; omega
  have hpt : p ∣ t := (hp.dvd_mul.mp (hth ▸ dvd_mul_right p (r + s))).resolve_right hph
  obtain ⟨k, hk⟩ := hpt
  have hsum : r + s = k * h := by
    apply Nat.eq_of_mul_eq_mul_left hp.pos
    rw [← hth, hk, mul_assoc]
  have hkpos : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp at hsum; omega)
  apply sort_parameters hw hr hs hkpos (Nat.pos_of_ne_zero (by intro hz0; simp [hz0] at hsum; omega)) hsum
  refine Or.inl ⟨?_,?_⟩
  · rw [show 5*w*r*s=5*r*s*w by ring, ← hk, ht]
  · rw [hxw,hh]
    simp only [mul_comm, mul_left_comm]
    exact List.Perm.refl _

private theorem typeII {p x y z : ℕ} (hp : Nat.Prime p)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hpx : ¬ p ∣ x)
    (he : Decomposition p x (p * y) (p * z)) : DenominatorForm p [x,p*y,p*z] := by
  obtain ⟨g, r, s, hg, hrs, rfl, rfl⟩ :=
    Nat.exists_coprime' (Nat.gcd_pos_of_pos_left z hy)
  have hr : 0 < r := Nat.pos_of_ne_zero (by rintro rfl; simp at hy)
  have hs : 0 < s := Nat.pos_of_ne_zero (by rintro rfl; simp at hz)
  have hred : 5 * x * g * (r * s) = p * g * (r * s) + x * (1 * (r + s)) := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (Nat.mul_pos hp.pos hp.pos) hg)
    unfold Decomposition at he
    calc
      _ = 5 * x * (p * (r * g)) * (p * (s * g)) := by ring
      _ = _ := he
      _ = _ := by ring
  obtain ⟨w, hw, hxw, hwe, hd⟩ :=
    extract_quotient hr hs hx (by simpa only [one_mul] using coprime_mul_sum hrs) hred
  have hpw : ¬ p ∣ w := fun hd => hpx (hxw ▸ dvd_mul_of_dvd_right hd (r * s))
  obtain ⟨h, hh⟩ := (hp.coprime_iff_not_dvd.mpr hpw).symm.dvd_of_dvd_mul_left hd
  have he' : (5 * r * s * w) * h = p * h + (r + s) := by
    apply Nat.eq_of_mul_eq_mul_left hw
    calc
      _ = 5 * r * s * w * g := by rw [hh]; ring
      _ = _ := hwe
      _ = _ := by rw [hh]; ring
  let k := 5 * r * s * w - p
  have hle : p ≤ 5 * r * s * w := by
    by_contra! hlt
    have := Nat.mul_le_mul_right h (show 5 * r * s * w ≤ p by omega)
    omega
  have hk : k + p = 5 * r * s * w := Nat.sub_add_cancel hle
  have hsum : r + s = k * h := by
    have he'' := congrArg (fun n : ℕ => n * h) hk
    rw [Nat.add_mul, he'] at he''
    omega
  have hkpos : 0 < k := Nat.pos_of_ne_zero (by
    intro hzero
    simp [hzero] at hsum
    omega)
  apply sort_parameters hw hr hs hkpos (Nat.pos_of_ne_zero (by intro hz0; simp [hz0] at hsum; omega)) hsum
  refine Or.inr ⟨?_,?_⟩
  · rw [show 5*w*r*s=5*r*s*w by ring, ← hk, add_comm]
  · rw [hxw,hh]
    simp only [mul_comm, mul_left_comm]
    exact List.Perm.refl _

private theorem no_all_multiples {p x y z : ℕ} (hp : 0 < p)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (he : Decomposition p (p * x) (p * y) (p * z)) : False := by
  have hred : 5 * (x * y * z) = y * z + x * z + x * y := by
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < p * p * p)
    unfold Decomposition at he
    calc
      _ = 5 * (p * x) * (p * y) * (p * z) := by ring
      _ = _ := he
      _ = _ := by ring
  have hxy : x * y ≤ x * y * z := by
    simpa using Nat.mul_le_mul_left (x * y) (show 1 ≤ z by omega)
  have hxz : x * z ≤ x * y * z := by
    simpa [mul_assoc, mul_comm, mul_left_comm] using
      Nat.mul_le_mul_left (x * z) (show 1 ≤ y by omega)
  have hyz : y * z ≤ x * y * z := by
    simpa [mul_assoc, mul_comm, mul_left_comm] using
      Nat.mul_le_mul_left (y * z) (show 1 ≤ x by omega)
  have : 0 < x * y * z := by positivity
  omega

theorem denominators_of_decomposition {p x y z : ℕ} (hp : Nat.Prime p) (hp5 : 5 < p)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (he : Decomposition p x y z) :
    DenominatorForm p [x,y,z] := by
  have swap : [x,y,z].Perm [y,x,z] := List.Perm.swap _ _ _
  have rotate : [x,y,z].Perm [z,x,y] :=
    (List.Perm.cons x (List.Perm.swap _ _ _)).trans (List.Perm.swap _ _ _)
  have hprod : p ∣ x * y * z := by
    have h5 : ¬ p ∣ 5 := fun hd => (not_le_of_gt hp5) (Nat.le_of_dvd (by decide) hd)
    apply (hp.dvd_mul.mp ?_).resolve_left h5
    have he' : 5 * (x * y * z) = p * (y * z + x * z + x * y) := by
      simpa [Decomposition, mul_assoc] using he
    rw [he']
    exact dvd_mul_right p _
  have hyxz : Decomposition p y x z := by
    unfold Decomposition at he ⊢
    convert he using 1 <;> ring
  have hzxy : Decomposition p z x y := by
    unfold Decomposition at he ⊢
    convert he using 1 <;> ring
  have hx' : ∀ {u : ℕ}, x = p * u → 0 < u := fun h =>
    Nat.pos_of_ne_zero (by intro hzero; simp [h, hzero] at hx)
  have hy' : ∀ {u : ℕ}, y = p * u → 0 < u := fun h =>
    Nat.pos_of_ne_zero (by intro hzero; simp [h, hzero] at hy)
  have hz' : ∀ {u : ℕ}, z = p * u → 0 < u := fun h =>
    Nat.pos_of_ne_zero (by intro hzero; simp [h, hzero] at hz)
  by_cases dx : p ∣ x <;> by_cases dy : p ∣ y <;> by_cases dz : p ∣ z
  · obtain ⟨a, ha⟩ := dx
    obtain ⟨b, hb⟩ := dy
    obtain ⟨c, hc⟩ := dz
    exact (no_all_multiples hp.pos (hx' ha) (hy' hb) (hz' hc)
      (by simpa only [ha, hb, hc] using he)).elim
  · obtain ⟨a, ha⟩ := dx
    obtain ⟨b, hb⟩ := dy
    apply transfer rotate
    rw [ha,hb]
    exact typeII hp hz (hx' ha) (hy' hb) dz (by simpa only [ha, hb] using hzxy)
  · obtain ⟨a, ha⟩ := dx
    obtain ⟨c, hc⟩ := dz
    apply transfer swap
    rw [ha,hc]
    exact typeII hp hy (hx' ha) (hz' hc) dy (by simpa only [ha, hc] using hyxz)
  · obtain ⟨a, ha⟩ := dx
    rw [ha]
    exact typeI hp (hx' ha) hy hz dy dz (by simpa only [ha] using he)
  · obtain ⟨b, hb⟩ := dy
    obtain ⟨c, hc⟩ := dz
    rw [hb,hc]
    exact typeII hp hx (hy' hb) (hz' hc) dx (by simpa only [hb, hc] using he)
  · obtain ⟨b, hb⟩ := dy
    apply transfer swap
    rw [hb]
    exact typeI hp (hy' hb) hx hz dx dz (by simpa only [hb] using hyxz)
  · obtain ⟨c, hc⟩ := dz
    apply transfer rotate
    rw [hc]
    exact typeI hp (hz' hc) hx hy dx dy (by simpa only [hc] using hzxy)
  · rcases hp.dvd_mul.mp hprod with dxy | d
    · exact ((hp.dvd_mul.mp dxy).elim dx dy).elim
    · exact (dz d).elim

theorem normalForm_of_decomposition {p x y z : ℕ} (hp : Nat.Prime p) (hp5 : 5 < p)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (he : Decomposition p x y z) :
    NormalForm p := by
  obtain ⟨w,r,s,k,h,_,hr,hs,_,hk,_,hsum,ht⟩ := denominators_of_decomposition hp hp5 hx hy hz he
  refine ⟨r,s,k,hr,hs,hk,⟨h,hsum⟩,?_⟩
  rcases ht with ⟨H,_⟩ | ⟨H,_⟩
  · exact Or.inr ⟨w,by rw [← H]; ring⟩
  · exact Or.inl ⟨w,by rw [← H]; ring⟩

#print axioms denominators_of_decomposition

theorem decomposition_iff_normalForm {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 < p) :
    (∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ Decomposition p x y z) ↔ NormalForm p := by
  constructor
  · rintro ⟨x, y, z, hx, hy, hz, he⟩
    exact normalForm_of_decomposition hp hp5 hx hy hz he
  · exact decomposition_of_normalForm hp.pos

open SierpinskiEgyptianFractionConjecture (HasSierpinskiDecomposition)

/-- Clearing the positive denominators gives the natural-number decomposition. -/
theorem hasSierpinskiDecomposition_iff_decomposition {p : ℕ} (hp : 0 < p) :
    HasSierpinskiDecomposition p ↔
      ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ Decomposition p x y z := by
  have clear {x y z : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
      ((5 : ℚ) / p = 1 / (x : ℚ) + 1 / (y : ℚ) + 1 / (z : ℚ)) ↔
        Decomposition p x y z := by
    have hpq : (p : ℚ) ≠ 0 := by positivity
    have hxq : (x : ℚ) ≠ 0 := by positivity
    have hyq : (y : ℚ) ≠ 0 := by positivity
    have hzq : (z : ℚ) ≠ 0 := by positivity
    unfold Decomposition
    have cast_eq :
        ((5 : ℚ) * x * y * z = (p : ℚ) * ((y : ℚ) * z + x * z + x * y)) ↔
          5 * x * y * z = p * (y * z + x * z + x * y) := by
      norm_cast
    rw [← cast_eq]
    constructor
    · intro h
      field_simp [hpq, hxq, hyq, hzq] at h
      linear_combination h
    · intro h
      field_simp [hpq, hxq, hyq, hzq]
      linear_combination h
  constructor
  · rintro ⟨x, y, z, hx, hy, hz, h⟩
    exact ⟨x, y, z, hx, hy, hz, (clear hx hy hz).mp h⟩
  · rintro ⟨x, y, z, hx, hy, hz, h⟩
    exact ⟨x, y, z, hx, hy, hz, (clear hx hy hz).mpr h⟩

/-- For primes above five, the official rational predicate is equivalent to the normal form. -/
theorem hasSierpinskiDecomposition_iff_normalForm {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 < p) :
    HasSierpinskiDecomposition p ↔ NormalForm p :=
  (hasSierpinskiDecomposition_iff_decomposition hp.pos).trans (decomposition_iff_normalForm hp hp5)

#print axioms decomposition_of_normalForm
#print axioms normalForm_of_decomposition
#print axioms decomposition_iff_normalForm
#print axioms hasSierpinskiDecomposition_iff_normalForm

end SierpinskiPrimeNormalForm
