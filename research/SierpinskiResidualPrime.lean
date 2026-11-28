import SierpinskiResidueCover
import SierpinskiPrimeNormalForm
import OMAReductions.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R1

/-! The parent reduction and residue cover leave only primes congruent to 1 modulo 278460. -/

namespace SierpinskiResidualPrime

open SierpinskiEgyptianFractionConjecture
open OMA.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R1

private theorem decomposition_of_other_residue {p : ℕ} (hp : p.Prime)
    (h180 : p % 180 = 1) (hlarge : 18001 < p) (hresidue : p % 278460 ≠ 1) :
    HasSierpinskiDecomposition p :=
  (SierpinskiPrimeNormalForm.hasSierpinskiDecomposition_iff_normalForm hp (by omega)).mpr
    (SierpinskiResidueCover.normalForm_of_prime_mod278460 hp hlarge h180 hresidue)

/-- The universal decomposition statement is equivalent to its restriction to the residual primes. -/
theorem universal_iff_residual_primes :
    (∀ n : ℕ, 2 ≤ n → HasSierpinskiDecomposition n) ↔
      (∀ p : ℕ, p.Prime → p % 278460 = 1 → HasSierpinskiDecomposition p) := by
  constructor
  · intro h p hp _
    exact h p hp.two_le
  · intro h n hn
    refine main ?_ ?_ (n := n) hn
    · intro p hp h180 hlarge _
      by_cases hresidue : p % 278460 = 1
      · exact h p hp hresidue
      · exact decomposition_of_other_residue hp h180 hlarge hresidue
    · intro p hp h180 hlarge _ _
      by_cases hresidue : p % 278460 = 1
      · exact h p hp hresidue
      · exact decomposition_of_other_residue hp h180 hlarge hresidue

/-- Adding the residual congruence to the parent hypothesis H2 gives an equivalent hypothesis. -/
theorem restricted_h2_iff_h2 :
    (∀ p : ℕ, p.Prime → p % 180 = 1 → 18001 < p → ¬ ((p + 4) / 5).Prime →
      (∀ q : ℕ, q ∣ (p + 4) / 5 → q % 4 ≠ 3) →
      p % 278460 = 1 → HasSierpinskiDecomposition p) ↔ H2 := by
  constructor
  · intro h p hp h180 hlarge hcomposite hdivisors
    by_cases hresidue : p % 278460 = 1
    · exact h p hp h180 hlarge hcomposite hdivisors hresidue
    · exact decomposition_of_other_residue hp h180 hlarge hresidue
  · intro h p hp h180 hlarge hcomposite hdivisors _
    exact h p hp h180 hlarge hcomposite hdivisors

#print axioms universal_iff_residual_primes
#print axioms restricted_h2_iff_h2

end SierpinskiResidualPrime
