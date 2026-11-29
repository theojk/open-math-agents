import SierpinskiFactoredIndexReduction
import SierpinskiTwoPrimeIndexCover

/-! The listed-pair reductions for the Sierpiński conjecture and H2 can both
be restricted to indices with at least three distinct prime factors. -/

namespace SierpinskiThreePrimeIndexReduction

open SierpinskiEgyptianFractionConjecture (HasSierpinskiDecomposition)
open SierpinskiTwelveQuotients (TwelveQuotientsNeutral)
open SierpinskiIndexFactorSupport (Residual)
open SierpinskiTwoPrimeIndexCover (normalForm_of_index_at_most_two_prime_factors)
open OMA.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R1 (H2)

private theorem decomposition_of_three_prime_factor_case {t : ℕ}
    (hp : (1 + 278460 * t).Prime)
    (h : 3 ≤ t.primeFactors.card → HasSierpinskiDecomposition (1 + 278460 * t)) :
    HasSierpinskiDecomposition (1 + 278460 * t) := by
  by_cases ht : 3 ≤ t.primeFactors.card
  · exact h ht
  · have hn := normalForm_of_index_at_most_two_prime_factors hp (by omega)
    have hp2 := hp.two_le
    exact (SierpinskiPrimeNormalForm.hasSierpinskiDecomposition_iff_normalForm hp (by omega)).mpr hn

/-- The official conjecture reduces to twelve-neutral primes with a listed
pair and at least three distinct prime factors in the index. -/
theorem universal_iff_three_distinct_prime_factors :
    (type_of% @SierpinskiEgyptianFractionConjecture.sierpinski_egyptian_fraction_conjecture) ↔
      ∀ t : ℕ, (1 + 278460 * t).Prime → TwelveQuotientsNeutral (1 + 278460 * t) →
        Residual t → 3 ≤ t.primeFactors.card → HasSierpinskiDecomposition (1 + 278460 * t) := by
  rw [SierpinskiFactoredIndexReduction.universal_iff_factored_index]
  constructor
  · intro h t hp hn hr _
    exact h t hp hn hr
  · intro h t hp hn hr
    exact decomposition_of_three_prime_factor_case hp (h t hp hn hr)

/-- H2 has the same index restriction and retains its cofactor hypothesis. -/
theorem h2_iff_three_distinct_prime_factors :
    H2 ↔ ∀ t : ℕ, (1 + 278460 * t).Prime → ¬ ((1 + 278460 * t + 4) / 5).Prime →
      TwelveQuotientsNeutral (1 + 278460 * t) → Residual t → 3 ≤ t.primeFactors.card →
      HasSierpinskiDecomposition (1 + 278460 * t) := by
  rw [SierpinskiFactoredIndexReduction.h2_iff_factored_index]
  constructor
  · intro h t hp hc hn hr _
    exact h t hp hc hn hr
  · intro h t hp hc hn hr
    exact decomposition_of_three_prime_factor_case hp (h t hp hc hn hr)

#print axioms universal_iff_three_distinct_prime_factors
#print axioms h2_iff_three_distinct_prime_factors

end SierpinskiThreePrimeIndexReduction
