import SierpinskiTwelveQuotients
import Mathlib.Data.Nat.Factorization.Induction

/-! Pointwise restrictions on the prime divisors of a counterexample to the
official Sierpiński Egyptian fraction conjecture. -/

namespace SierpinskiCounterexampleFactors

open SierpinskiEgyptianFractionConjecture (HasSierpinskiDecomposition sierpinski_small_cases)
open SierpinskiTwelveQuotients (TwelveQuotientsNeutral decomposition_of_not_twelveQuotientsNeutral)
open OMA.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R1
  (initial_progression prime_outside_one_mod_one_eighty scale_decomposition)

private theorem decomposition_of_prime_outside_residue {p : ℕ} (hp : p.Prime)
    (hresidue : p % 278460 ≠ 1) : HasSierpinskiDecomposition p := by
  have hp2 := hp.two_le
  by_cases hsmall : p ≤ 5
  · have hs := sierpinski_small_cases
    interval_cases p <;> tauto
  by_cases h180 : p % 180 = 1
  · by_cases hbound : p ≤ 18001
    · convert initial_progression (p / 180) (by omega) (by omega) using 1
      omega
    · exact (SierpinskiPrimeNormalForm.hasSierpinskiDecomposition_iff_normalForm hp (by omega)).mpr
        (SierpinskiResidueCover.normalForm_of_prime_mod278460 hp (by omega) h180 hresidue)
  · exact prime_outside_one_mod_one_eighty p hp (by omega) h180

/-- A prime divisor outside the residual class or failing a quotient test gives
a decomposition of the whole number. -/
theorem decomposition_of_prime_dvd {n p : ℕ} (hn : 2 ≤ n) (hp : p.Prime)
    (hd : p ∣ n) (h : p % 278460 ≠ 1 ∨ ¬ TwelveQuotientsNeutral p) :
    HasSierpinskiDecomposition n := by
  obtain ⟨k, rfl⟩ := hd
  have hk : 0 < k := Nat.pos_of_ne_zero (by
    rintro rfl
    simp at hn)
  apply scale_decomposition hk
  by_cases hresidue : p % 278460 = 1
  · exact decomposition_of_not_twelveQuotientsNeutral hp hresidue (h.resolve_left (by simpa))
  · exact decomposition_of_prime_outside_residue hp hresidue

/-- Every prime divisor of a counterexample is in the residual class and passes
all twelve quotient tests. -/
theorem prime_dvd_of_counterexample {n p : ℕ} (hn : 2 ≤ n)
    (hcounter : ¬ HasSierpinskiDecomposition n) (hp : p.Prime) (hd : p ∣ n) :
    p % 278460 = 1 ∧ TwelveQuotientsNeutral p := by
  constructor
  · by_contra hresidue
    exact hcounter (decomposition_of_prime_dvd hn hp hd (Or.inl hresidue))
  · by_contra hneutral
    exact hcounter (decomposition_of_prime_dvd hn hp hd (Or.inr hneutral))

private theorem residue_of_prime_divisors (n : ℕ) (hn : n ≠ 0)
    (h : ∀ p : ℕ, p.Prime → p ∣ n → p % 278460 = 1) : n % 278460 = 1 := by
  induction n using Nat.recOnMul with
  | zero => exact (hn rfl).elim
  | one => rfl
  | prime p hp => exact h p hp (dvd_refl p)
  | mul a b iha ihb =>
    have ha := iha (left_ne_zero_of_mul hn)
      (fun p hp hd => h p hp (dvd_mul_of_dvd_left hd b))
    have hb := ihb (right_ne_zero_of_mul hn)
      (fun p hp hd => h p hp (dvd_mul_of_dvd_right hd a))
    rw [Nat.mul_mod, ha, hb]

/-- The counterexample itself lies in the residual class. -/
theorem mod278460_of_counterexample {n : ℕ} (hn : 2 ≤ n)
    (hcounter : ¬ HasSierpinskiDecomposition n) : n % 278460 = 1 :=
  residue_of_prime_divisors n (by omega)
    (fun p hp hd => (prime_dvd_of_counterexample hn hcounter hp hd).1)

#print axioms decomposition_of_prime_dvd
#print axioms prime_dvd_of_counterexample
#print axioms mod278460_of_counterexample

end SierpinskiCounterexampleFactors
