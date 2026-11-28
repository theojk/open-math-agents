import SierpinskiTwelveQuotients
import SierpinskiFiveCofactor
import SierpinskiPrimeIndexCover

/-! The prime and coprime index covers restrict the twelve-neutral residual primes
to composite indices that have a common prime factor with `43890`. -/

namespace SierpinskiCompositeIndexReduction

open SierpinskiEgyptianFractionConjecture (HasSierpinskiDecomposition)
open SierpinskiTwelveQuotients (TwelveQuotientsNeutral)
open OMA.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R1 (H2)

private theorem decomposition_of_index_normalForm {t : ℕ}
    (hp : (1 + 278460 * t).Prime) (hn : SierpinskiFiveCofactor.NormalForm (1 + 278460 * t)) :
    HasSierpinskiDecomposition (1 + 278460 * t) := by
  have hp5 : 5 < 1 + 278460 * t := by
    have := hp.two_le
    omega
  exact (SierpinskiPrimeNormalForm.hasSierpinskiDecomposition_iff_normalForm hp hp5).mpr hn

/-- A prime in the residual progression with prime index has a three-term
unit-fraction decomposition of `5 / p`. -/
theorem hasSierpinskiDecomposition_of_prime_index {t : ℕ}
    (hp : (1 + 278460 * t).Prime) (ht : t.Prime) :
    HasSierpinskiDecomposition (1 + 278460 * t) :=
  decomposition_of_index_normalForm hp (SierpinskiPrimeIndexCover.normalForm_of_prime_index hp ht)

private theorem decomposition_of_composite_index_case {p : ℕ}
    (hp : p.Prime) (hpmod : p % 278460 = 1)
    (h : (∃ t : ℕ, p = 1 + 278460 * t ∧ 1 < t ∧ ¬ t.Prime ∧ ¬ t.Coprime 43890) →
      HasSierpinskiDecomposition p) :
    HasSierpinskiDecomposition p := by
  let t := p / 278460
  have hindex : p = 1 + 278460 * t := by
    dsimp [t]
    omega
  have hprime : (1 + 278460 * t).Prime := by
    rw [← hindex]
    exact hp
  by_cases ht : t.Prime
  · rw [hindex]
    exact hasSierpinskiDecomposition_of_prime_index hprime ht
  by_cases hc : t.Coprime 43890
  · rw [hindex]
    exact decomposition_of_index_normalForm hprime
      (SierpinskiPrimeIndexCover.normalForm_of_index_coprime hprime hc)
  have htone : t ≠ 1 := by
    intro heq
    exact hc (heq ▸ Nat.coprime_one_left 43890)
  have hp2 := hprime.two_le
  exact h ⟨t, hindex, by omega, ht, hc⟩

/-- The official conjecture reduces to twelve-neutral primes whose index is
composite and has a common prime factor with `43890`. -/
theorem universal_iff_composite_index :
    (type_of% @SierpinskiEgyptianFractionConjecture.sierpinski_egyptian_fraction_conjecture) ↔
      (∀ p : ℕ, p.Prime → TwelveQuotientsNeutral p →
        (∃ t : ℕ, p = 1 + 278460 * t ∧ 1 < t ∧ ¬ t.Prime ∧ ¬ t.Coprime 43890) →
        HasSierpinskiDecomposition p) := by
  rw [SierpinskiTwelveQuotients.universal_iff_twelve_quotients_neutral]
  constructor
  · rintro h p hp hn ⟨t, rfl, _, _, _⟩
    exact h _ hp (by omega) hn
  · intro h p hp hpmod hn
    exact decomposition_of_composite_index_case hp hpmod (h p hp hn)

/-- Parent H2 reduces to the same index family within its original hypotheses. -/
theorem h2_iff_composite_index :
    H2 ↔
      (∀ p : ℕ, p.Prime → p % 180 = 1 → 18001 < p → ¬ ((p + 4) / 5).Prime →
        (∀ q : ℕ, q ∣ (p + 4) / 5 → q % 4 ≠ 3) → TwelveQuotientsNeutral p →
        (∃ t : ℕ, p = 1 + 278460 * t ∧ 1 < t ∧ ¬ t.Prime ∧ ¬ t.Coprime 43890) →
        HasSierpinskiDecomposition p) := by
  constructor
  · intro h p hp h180 hlarge hcofactor hdivisors _ _
    exact h p hp h180 hlarge hcofactor hdivisors
  · intro h
    apply SierpinskiSixQuotients.h2_iff_six_quotients_neutral.mpr
    intro p hp hpmod hcofactor hdivisors _
    by_cases hn : TwelveQuotientsNeutral p
    · have hp2 := hp.two_le
      exact decomposition_of_composite_index_case hp hpmod
        (h p hp (by omega) (by omega) hcofactor hdivisors hn)
    · exact SierpinskiTwelveQuotients.decomposition_of_not_twelveQuotientsNeutral hp hpmod hn

#print axioms hasSierpinskiDecomposition_of_prime_index
#print axioms universal_iff_composite_index
#print axioms h2_iff_composite_index

end SierpinskiCompositeIndexReduction
