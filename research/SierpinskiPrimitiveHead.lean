import SierpinskiWeightTwo
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic

/-! An odd cofactor satisfies the H2 divisor condition exactly when it is a
sum of two coprime squares, including when its prime factors repeat. -/

namespace SierpinskiPrimitiveHead

def PrimitiveSum (n : ℕ) : Prop := ∃ x y : ℕ, x.Coprime y ∧ n = x ^ 2 + y ^ 2

private theorem prime_not_dvd_coordinate {q c d : ℕ} (hq : q.Prime) (h : c ^ 2 + d ^ 2 = q) :
    ¬ q ∣ c := by
  intro hc
  have hqsum : q ∣ c ^ 2 + d ^ 2 := h ▸ dvd_refl q
  have hdc : q ∣ d := hq.dvd_of_dvd_pow ((Nat.dvd_add_iff_right (dvd_pow hc (by decide : 2 ≠ 0))).mpr hqsum)
  have hbig : q ^ 2 ∣ q := (Nat.dvd_add (pow_dvd_pow_of_dvd hc 2) (pow_dvd_pow_of_dvd hdc 2)).trans (show c^2 + d^2 ∣ q by rw [h])
  have bound := Nat.le_of_dvd hq.pos hbig
  nlinarith [hq.two_le]

/-- Any prime dividing both coordinates of a Gaussian product of (a,b) and
(c,d), where (a,b) is primitive, must divide the norm of (c,d). -/
private theorem prime_dvd_norm {l q : ℕ} {a b c d : ℤ}
    (hl : l.Prime) (hab : a.natAbs.Coprime b.natAbs) (hcd : c^2 + d^2 = q)
    (hx : (l : ℤ) ∣ a*c-b*d) (hy : (l : ℤ) ∣ a*d+b*c) : l ∣ q := by
  have hl' : Prime (l : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hl)
  have hx' : (l : ℤ) ∣ a * (q : ℤ) := by
    rw [← hcd, show a * (c ^ 2 + d ^ 2) = (a*c-b*d)*c + (a*d+b*c)*d by ring]
    exact dvd_add (dvd_mul_of_dvd_left hx _) (dvd_mul_of_dvd_left hy _)
  have hy' : (l : ℤ) ∣ b * (q : ℤ) := by
    rw [← hcd, show b * (c ^ 2 + d ^ 2) = (a*d+b*c)*c - (a*c-b*d)*d by ring]
    exact dvd_sub (dvd_mul_of_dvd_left hy _) (dvd_mul_of_dvd_left hx _)
  by_contra hn
  have hn' : ¬ (l : ℤ) ∣ (q : ℤ) := fun hd => hn (Int.natCast_dvd_natCast.mp hd)
  exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨l, hl, Int.natCast_dvd.mp ((hl'.dvd_mul.mp hx').resolve_right hn'),
    Int.natCast_dvd.mp ((hl'.dvd_mul.mp hy').resolve_right hn')⟩) hab

private theorem product_coprime {q : ℕ} {a b c d : ℤ}
    (hq : q.Prime) (hab : a.natAbs.Coprime b.natAbs) (hcd : c^2 + d^2 = q)
    (hgood : ¬ (q : ℤ) ∣ a*c-b*d) :
    (a*c-b*d).natAbs.Coprime (a*d+b*c).natAbs := by
  by_contra hn
  obtain ⟨l, hl, hx, hy⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
  have hx' := Int.natCast_dvd.mpr hx
  have hd := prime_dvd_norm hl hab hcd hx' (Int.natCast_dvd.mpr hy)
  rcases (Nat.dvd_prime hq).mp hd with he | he
  · exact hl.ne_one he
  · exact hgood (he ▸ hx')

/-- At an odd prime, one of the two possible signs keeps the product primitive.
The choice of sign allows a prime already dividing n to occur again. -/
private theorem prime_mul {q n : ℕ} (hq : q.Prime) (hqmod : q % 4 = 1)
    (hn : PrimitiveSum n) : PrimitiveSum (q*n) := by
  obtain ⟨a, b, hab, hn⟩ := hn
  let _ : Fact q.Prime := ⟨hq⟩
  obtain ⟨c, d, hcd⟩ := Nat.Prime.sq_add_sq (p := q) (by omega)
  have hqc := prime_not_dvd_coordinate hq hcd
  have hqd := prime_not_dvd_coordinate hq (show d^2+c^2=q by omega)
  have hn' : (n : ℤ) = (a : ℤ)^2 + (b : ℤ)^2 := by exact_mod_cast hn
  have hcd' : (c : ℤ)^2 + (d : ℤ)^2 = (q : ℤ) := by exact_mod_cast hcd
  have hq' : Prime (q : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hq)
  have h2 : ¬ (q : ℤ) ∣ 2 := by
    intro hh
    have hh' : q ∣ 2 := by exact_mod_cast hh
    have := Nat.le_of_dvd (by decide : 0 < 2) hh'
    have := hq.two_le
    omega
  have build (v : ℤ) (hv : v^2 = (d : ℤ)^2)
      (hgood : ¬ (q : ℤ) ∣ (a : ℤ)*c-(b : ℤ)*v) : PrimitiveSum (q*n) := by
    let X := (a : ℤ)*c-(b : ℤ)*v
    let Y := (a : ℤ)*v+(b : ℤ)*c
    refine ⟨X.natAbs,Y.natAbs, product_coprime hq (by simpa using hab) (hv ▸ hcd') hgood, ?_⟩
    zify
    simp only [sq_abs]
    change (q : ℤ) * n = X^2 + Y^2
    dsimp [X,Y]
    rw [hn', ← hcd']
    linear_combination -((a : ℤ)^2 + (b : ℤ)^2) * hv
  by_cases hminus : (q : ℤ) ∣ (a : ℤ)*c - (b : ℤ)*d
  · apply build (-(d : ℤ)) (by ring)
    intro hplus
    rw [mul_neg, sub_neg_eq_add] at hplus
    have ha : (q : ℤ) ∣ (2 * ((a : ℤ)*c)) := by
      rw [show 2*((a : ℤ)*c) = ((a : ℤ)*c-(b : ℤ)*d) + ((a : ℤ)*c+(b : ℤ)*d) by ring]
      exact dvd_add hminus hplus
    have hb : (q : ℤ) ∣ (2 * ((b : ℤ)*d)) := by
      rw [show 2*((b : ℤ)*d) = ((a : ℤ)*c+(b : ℤ)*d) - ((a : ℤ)*c-(b : ℤ)*d) by ring]
      exact dvd_sub hplus hminus
    have hqa := (hq'.dvd_mul.mp ((hq'.dvd_mul.mp ha).resolve_left h2)).resolve_right
      (fun h => hqc (Int.natCast_dvd_natCast.mp h))
    have hqb := (hq'.dvd_mul.mp ((hq'.dvd_mul.mp hb).resolve_left h2)).resolve_right
      (fun h => hqd (Int.natCast_dvd_natCast.mp h))
    exact (Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨q, hq, Int.natCast_dvd_natCast.mp hqa, Int.natCast_dvd_natCast.mp hqb⟩) hab
  · exact build d rfl hminus

theorem primitiveSum_iff {n : ℕ} (ho : n % 2 = 1) :
    PrimitiveSum n ↔ ∀ q : ℕ, q.Prime → q ∣ n → q % 4 = 1 := by
  constructor
  · rintro ⟨x, y, hc, he⟩ q hq hd
    have hs := ZMod.isSquare_neg_one_of_eq_sq_add_sq_of_coprime he hc
    have hn : n ≠ 0 := by omega
    have hqmod := Nat.mod_four_ne_three_of_mem_primeFactors_of_isSquare_neg_one
      (Nat.mem_primeFactors.mpr ⟨hq, hd, hn⟩) hs
    have hqodd := SierpinskiWeightTwo.divisor_odd ho hd
    omega
  · intro h
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n = 1
      · subst n; exact ⟨1, 0, by decide, by decide⟩
      obtain ⟨q, hq, hqn⟩ := Nat.exists_prime_and_dvd hn
      obtain ⟨z, he⟩ := hqn
      have hqz : z ∣ n := he ▸ Nat.dvd_mul_left z q
      have hz : 0 < z := Nat.pos_of_dvd_of_pos hqz (by omega)
      have hzlt : z < n := by
        rw [he]
        simpa using Nat.mul_lt_mul_of_pos_right hq.one_lt hz
      have hqmod := h q hq (he ▸ Nat.dvd_mul_right q z)
      have hzrep := ih z hzlt (SierpinskiWeightTwo.divisor_odd ho hqz)
        (fun r hr hd => h r hr (hd.trans hqz))
      rw [he]
      exact prime_mul hq hqmod hzrep

/-- Multiplicative closure at modulus four converts the H2 condition on
all divisors to the equivalent condition on prime divisors. -/
theorem all_divisors_one {n : ℕ} (hn : 0 < n) (h : ∀ q : ℕ, q.Prime → q ∣ n → q % 4 = 1)
    {d : ℕ} (hd : d ∣ n) : d % 4 = 1 := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases hd1 : d = 1
    · simp [hd1]
    obtain ⟨q, hq, ⟨e, he⟩⟩ := Nat.exists_prime_and_dvd hd1
    have hdpos := Nat.pos_of_dvd_of_pos hd hn
    have hqmod := h q hq ((he ▸ Nat.dvd_mul_right q e).trans hd)
    have hepos : 0 < e := Nat.pos_of_dvd_of_pos (he ▸ Nat.dvd_mul_left e q) hdpos
    have helt : e < d := by rw [he]; simpa using Nat.mul_lt_mul_of_pos_right hq.one_lt hepos
    have hemod := ih e helt ((he ▸ Nat.dvd_mul_left e q).trans hd)
    rw [he, Nat.mul_mod, hqmod, hemod]

theorem primitiveSum_iff_divisors {n : ℕ} (ho : n % 2 = 1) :
    PrimitiveSum n ↔ ∀ d : ℕ, d ∣ n → d % 4 ≠ 3 := by
  rw [primitiveSum_iff ho]
  constructor
  · intro h d hd
    rw [all_divisors_one (by omega) h hd]
    decide
  · intro h q _ hd
    have := h q hd
    have := SierpinskiWeightTwo.divisor_odd ho hd
    omega

#print axioms primitiveSum_iff
#print axioms primitiveSum_iff_divisors

end SierpinskiPrimitiveHead
