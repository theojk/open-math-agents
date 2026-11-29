import SierpinskiPairSupport
import SierpinskiFourFactorReduction

/-! The official conjecture and H2 restricted by the prime-support obstruction
and the bound on the number of prime factors counted with multiplicity. -/

namespace SierpinskiPairSupportReduction

open SierpinskiEgyptianFractionConjecture (HasSierpinskiDecomposition)
open SierpinskiFourFactorReduction (universal_iff_four_prime_factors h2_iff_four_prime_factors)
open SierpinskiPairSupport (HasMinimalTriple hasMinimalTriple_of_no_decomposition)
open SierpinskiTwelveQuotients (TwelveQuotientsNeutral)
open OMA.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R1 (H2)

/-- For the official conjecture it suffices to handle twelve-neutral primes
whose indices contain a listed triple and at least four factors counted
with multiplicity. -/
theorem universal_iff_pair_support :
    (type_of% @SierpinskiEgyptianFractionConjecture.sierpinski_egyptian_fraction_conjecture) ↔
      ∀ t : ℕ, (1 + 278460 * t).Prime → TwelveQuotientsNeutral (1 + 278460 * t) →
        4 ≤ t.primeFactorsList.length → HasMinimalTriple t →
        HasSierpinskiDecomposition (1 + 278460 * t) := by
  constructor
  · intro h t hp hn _ _
    exact SierpinskiTwelveQuotients.universal_iff_twelve_quotients_neutral.mp h _ hp
      (by omega) hn
  · intro h
    apply universal_iff_four_prime_factors.mpr
    intro t hp hn _ _ h4
    by_contra hf
    exact hf (h t hp hn h4 (hasMinimalTriple_of_no_decomposition hp hf))

/-- H2 has the same index restriction and keeps the nonprime cofactor
hypothesis. -/
theorem h2_iff_pair_support :
    H2 ↔ ∀ t : ℕ, (1 + 278460 * t).Prime → ¬ ((1 + 278460 * t + 4) / 5).Prime →
      TwelveQuotientsNeutral (1 + 278460 * t) → 4 ≤ t.primeFactorsList.length →
      HasMinimalTriple t → HasSierpinskiDecomposition (1 + 278460 * t) := by
  constructor
  · intro h t hp hc hn _ _
    exact SierpinskiTwelveQuotients.h2_iff_twelve_quotients_neutral.mp h _ hp (by omega) hc hn
  · intro h
    apply h2_iff_four_prime_factors.mpr
    intro t hp hc hn _ _ h4
    by_contra hf
    exact hf (h t hp hc hn h4 (hasMinimalTriple_of_no_decomposition hp hf))

#print axioms universal_iff_pair_support
#print axioms h2_iff_pair_support

end SierpinskiPairSupportReduction
