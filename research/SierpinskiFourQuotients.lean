import SierpinskiResidualPrime
import SierpinskiQuadraticDivisor

/-! On the residual prime class, each of four quotient tests gives either a
Type I or a Type II witness with `w = 1` and `h = 1, 2`. -/

namespace SierpinskiFourQuotients

open SierpinskiEgyptianFractionConjecture (HasSierpinskiDecomposition)
open SierpinskiPrimeNormalForm (NormalForm hasSierpinskiDecomposition_iff_normalForm)
open OMA.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R1 (H2)

/-- Every positive divisor of `n` is congruent to one modulo five. -/
def AllPositiveDivisorsOneModFive (n : ℕ) : Prop :=
  ∀ d : ℕ, 0 < d → d ∣ n → d % 5 = 1

/-- The four Type I and Type II quotients for `w = 1` and `h = 1, 2`
have only positive divisors congruent to one modulo five. -/
def FourQuotientsNeutral (p : ℕ) : Prop :=
  AllPositiveDivisorsOneModFive ((p ^ 2 + 5) / 6) ∧
  AllPositiveDivisorsOneModFive ((5 * p + 1) / 6) ∧
  AllPositiveDivisorsOneModFive ((p ^ 2 + 20) / 21) ∧
  AllPositiveDivisorsOneModFive ((20 * p + 1) / 21)

/-- Division is exact in all four quotients on the residual class. -/
theorem quotient_denominators_dvd {p : ℕ} (hpmod : p % 278460 = 1) :
    6 ∣ p ^ 2 + 5 ∧ 6 ∣ 5 * p + 1 ∧ 21 ∣ p ^ 2 + 20 ∧ 21 ∣ 20 * p + 1 := by
  refine ⟨?_, by omega, ?_, by omega⟩
  · apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod, pow_two, Nat.mul_mod, show p % 6 = 1 by omega]
  · apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod, pow_two, Nat.mul_mod, show p % 21 = 1 by omega]

/-- Correct the residue of a quotient divisor using a divisor of the denominator. -/
private theorem exists_divisor_mod_five_eq_four {n m a d : ℕ}
    (hm : m ∣ n) (ha : a ∣ m) (ha5 : a % 5 = 2) (h3 : 3 ∣ m)
    (hn5 : n % 5 ≠ 0) (hd : d ∣ n / m) (hd5 : d % 5 ≠ 1) :
    ∃ f : ℕ, f ∣ n ∧ f % 5 = 4 := by
  have liftDivisor {b : ℕ} (hb : b ∣ m) : b * d ∣ n := by
    rw [← Nat.mul_div_cancel' hm]
    exact Nat.mul_dvd_mul hb hd
  have hdfull : d ∣ n := by simpa using liftDivisor (one_dvd m)
  have hd0 : d % 5 ≠ 0 := fun h =>
    hn5 (Nat.mod_eq_zero_of_dvd ((Nat.dvd_of_mod_eq_zero h).trans hdfull))
  rcases (show d % 5 = 2 ∨ d % 5 = 3 ∨ d % 5 = 4 by omega) with h | h | h
  · exact ⟨a * d, liftDivisor ha, by rw [Nat.mul_mod, ha5, h]⟩
  · exact ⟨3 * d, liftDivisor h3, by rw [Nat.mul_mod, h]⟩
  · exact ⟨d, hdfull, h⟩

/-- An odd number has only odd divisors. -/
private theorem divisor_odd {f n : ℕ} (hf : f ∣ n) (hn : n % 2 = 1) :
    f % 2 = 1 := by
  have hf0 : f % 2 ≠ 0 := fun h => by
    have hn0 := Nat.mod_eq_zero_of_dvd ((Nat.dvd_of_mod_eq_zero h).trans hf)
    omega
  omega

/-- The quadratic quotient at `h = 2` supplies a Type I witness. -/
theorem typeI_h2_of_quotientDivisor {p d : ℕ}
    (hpmod : p % 278460 = 1)
    (hd : d ∣ (p ^ 2 + 20) / 21) (hd5 : d % 5 ≠ 1) :
    ∃ r s k : ℕ, 0 < r ∧ 0 < s ∧ 0 < k ∧
      r + s = k * 2 ∧ 5 * r * s = p * k + 1 := by
  have hn5 : (p ^ 2 + 20) % 5 = 1 := by
    rw [Nat.add_mod, pow_two, Nat.mul_mod, show p % 5 = 1 by omega]
  obtain ⟨f, hf, hf5⟩ := exists_divisor_mod_five_eq_four
    (quotient_denominators_dvd hpmod).2.2.1 (a := 7) (by decide) (by decide)
    (by decide) (by omega) hd hd5
  have hn2 : (p ^ 2 + 20) % 2 = 1 := by
    rw [Nat.add_mod, pow_two, Nat.mul_mod, show p % 2 = 1 by omega]
  have hf2 := divisor_odd hf hn2
  have hsum : 10 ∣ p + f := by omega
  have hcop : f.Coprime 10 := by
    have hf10 : f % 10 = 9 := by omega
    change Nat.gcd f 10 = 1
    rw [Nat.gcd_comm, Nat.gcd_rec, hf10]
    decide
  have hfpos : 0 < f := by omega
  simpa using SierpinskiQuadraticDivisor.typeI_of_quadraticDivisor
    (h := 2) (w := 1) (by omega : 0 < p) (by decide) (by decide) hfpos hsum hf hcop

/-- The linear quotient at `h = 1` supplies a Type II witness. -/
theorem typeII_h1_of_quotientDivisor {p d : ℕ}
    (hpmod : p % 278460 = 1)
    (hd : d ∣ (5 * p + 1) / 6) (hd5 : d % 5 ≠ 1) :
    ∃ r s k : ℕ, 0 < r ∧ 0 < s ∧ 0 < k ∧ r + s = k ∧ 5 * r * s = p + k := by
  obtain ⟨f, hf, hf5⟩ := exists_divisor_mod_five_eq_four
    (quotient_denominators_dvd hpmod).2.1 (a := 2) (by decide) (by decide)
    (by decide) (by omega) hd hd5
  have hfmod : 5 ∣ f + 1 := by omega
  have hfpos : 0 < f := by omega
  simpa using SierpinskiQuadraticDivisor.typeII_of_dualDivisor
    (h := 1) (w := 1) (by decide) (by decide) hfpos (by simpa [Nat.add_comm] using hf) hfmod

private theorem normalForm_of_typeI {p h : ℕ}
    (hs : ∃ r s k : ℕ, 0 < r ∧ 0 < s ∧ 0 < k ∧
      r + s = k * h ∧ 5 * r * s = p * k + 1) : NormalForm p := by
  obtain ⟨r, s, k, hr, hs, hk, hsum, hprod⟩ := hs
  exact ⟨r, s, k, hr, hs, hk, ⟨h, hsum⟩, Or.inr (hprod ▸ dvd_refl _)⟩

private theorem normalForm_of_typeII {p h : ℕ}
    (hs : ∃ r s k : ℕ, 0 < r ∧ 0 < s ∧ 0 < k ∧
      r + s = k * h ∧ 5 * r * s = p + k) : NormalForm p := by
  obtain ⟨r, s, k, hr, hs, hk, hsum, hprod⟩ := hs
  exact ⟨r, s, k, hr, hs, hk, ⟨h, hsum⟩, Or.inl (hprod ▸ dvd_refl _)⟩

/-- A positive divisor with residue other than one in any of the four
quotients gives a rational Sierpiński decomposition. -/
theorem decomposition_of_not_fourQuotientsNeutral {p : ℕ} (hp : p.Prime)
    (hpmod : p % 278460 = 1) (hn : ¬ FourQuotientsNeutral p) :
    HasSierpinskiDecomposition p := by
  have hp2 := hp.two_le
  apply (hasSierpinskiDecomposition_iff_normalForm hp (by omega)).mpr
  by_contra hnf
  apply hn
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d _ hd
    by_contra hd5
    apply hnf
    apply normalForm_of_typeI (h := 1)
    simpa using SierpinskiQuadraticDivisor.typeI_of_quotientDivisor hp.pos
      (by omega) (quotient_denominators_dvd hpmod).1 hd hd5
  · intro d _ hd
    by_contra hd5
    apply hnf
    apply normalForm_of_typeII (h := 1)
    simpa using typeII_h1_of_quotientDivisor hpmod hd hd5
  · intro d _ hd
    by_contra hd5
    exact hnf (normalForm_of_typeI (typeI_h2_of_quotientDivisor hpmod hd hd5))
  · intro d _ hd
    by_contra hd5
    exact hnf (normalForm_of_typeII (SierpinskiQuadraticDivisor.typeII_of_mod278460 hpmod hd hd5))

/-- The universal conjecture reduces to the residual primes with four neutral quotients. -/
theorem universal_iff_four_quotients_neutral :
    (type_of% @SierpinskiEgyptianFractionConjecture.sierpinski_egyptian_fraction_conjecture) ↔
      (∀ p : ℕ, p.Prime → p % 278460 = 1 → FourQuotientsNeutral p →
        HasSierpinskiDecomposition p) := by
  rw [SierpinskiResidualPrime.universal_iff_residual_primes]
  constructor
  · intro h p hp hpmod _
    exact h p hp hpmod
  · intro h p hp hpmod
    by_cases hn : FourQuotientsNeutral p
    · exact h p hp hpmod hn
    · exact decomposition_of_not_fourQuotientsNeutral hp hpmod hn

/-- The parent H2 reduces to the same four tests within its cofactor family. -/
theorem h2_iff_four_quotients_neutral :
    H2 ↔
      (∀ p : ℕ, p.Prime → p % 278460 = 1 → ¬ ((p + 4) / 5).Prime →
        (∀ q : ℕ, q ∣ (p + 4) / 5 → q % 4 ≠ 3) → FourQuotientsNeutral p →
        HasSierpinskiDecomposition p) := by
  rw [← SierpinskiResidualPrime.restricted_h2_iff_h2]
  constructor
  · intro h p hp hpmod hcomposite hdivisors _
    have hp2 := hp.two_le
    exact h p hp (by omega) (by omega) hcomposite hdivisors hpmod
  · intro h p hp _ _ hcomposite hdivisors hpmod
    by_cases hn : FourQuotientsNeutral p
    · exact h p hp hpmod hcomposite hdivisors hn
    · exact decomposition_of_not_fourQuotientsNeutral hp hpmod hn

#print axioms quotient_denominators_dvd
#print axioms typeI_h2_of_quotientDivisor
#print axioms typeII_h1_of_quotientDivisor
#print axioms decomposition_of_not_fourQuotientsNeutral
#print axioms universal_iff_four_quotients_neutral
#print axioms h2_iff_four_quotients_neutral

end SierpinskiFourQuotients
