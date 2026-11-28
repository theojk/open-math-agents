import SierpinskiCompositeIndexReduction
import SierpinskiIndexFactorSupport

/-! Reduction of the Sierpiński conjecture and H2 to indices containing a
listed pair of prime factors with a positive cofactor greater than one. -/

namespace SierpinskiFactoredIndexReduction

open SierpinskiEgyptianFractionConjecture (HasSierpinskiDecomposition)
open SierpinskiTwelveQuotients (TwelveQuotientsNeutral)
open SierpinskiIndexFactorSupport (Residual)
open OMA.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R1 (H2)

private theorem decomposition_of_normalForm {t : ℕ} (hp : (1 + 278460*t).Prime)
    (hn : SierpinskiFiveCofactor.NormalForm (1 + 278460*t)) :
    HasSierpinskiDecomposition (1 + 278460*t) := by
  have := hp.two_le
  exact (SierpinskiPrimeNormalForm.hasSierpinskiDecomposition_iff_normalForm hp (by omega)).mpr hn

/-- Both prime factors of the index may be equal. -/
theorem decomposition_of_semiprime_index {q r : ℕ} (hq : q.Prime) (hr : r.Prime)
    (hp : (1 + 278460*(q*r)).Prime) : HasSierpinskiDecomposition (1 + 278460*(q*r)) :=
  decomposition_of_normalForm hp
    (SierpinskiSemiprimeIndexCover.normalForm_of_semiprime_index hq hr hp)

/-- The exponent may be any natural number. -/
theorem decomposition_of_prime_power_index {q e : ℕ} (hq : q.Prime)
    (hp : (1 + 278460*q^e).Prime) : HasSierpinskiDecomposition (1 + 278460*q^e) :=
  decomposition_of_normalForm hp (SierpinskiIndexFactorSupport.normalForm_of_prime_power_index hq hp)

private theorem of_remaining {p : ℕ} (hp : p.Prime) (hpmod : p % 278460 = 1)
    (h : ∀ t, p = 1 + 278460*t → Residual t → HasSierpinskiDecomposition p) :
    HasSierpinskiDecomposition p := by
  let t := p / 278460
  have he : p = 1 + 278460*t := by dsimp [t]; omega
  have hp' : (1 + 278460*t).Prime := he ▸ hp
  by_cases hn : SierpinskiFiveCofactor.NormalForm (1 + 278460*t)
  · rw [he]
    exact decomposition_of_normalForm hp' hn
  · exact h t he (SierpinskiIndexFactorSupport.residual_of_no_normalForm hp' hn)

/-- It suffices to solve the twelve-neutral residual primes with a listed pair
dividing the index and a third factor. -/
theorem universal_iff_factored_index :
    (type_of% @SierpinskiEgyptianFractionConjecture.sierpinski_egyptian_fraction_conjecture) ↔
      ∀ t : ℕ, (1 + 278460*t).Prime → TwelveQuotientsNeutral (1 + 278460*t) →
        Residual t → HasSierpinskiDecomposition (1 + 278460*t) := by
  rw [SierpinskiTwelveQuotients.universal_iff_twelve_quotients_neutral]
  constructor
  · intro h t hp hn _
    exact h _ hp (by omega) hn
  · intro h p hp hpmod hn
    apply of_remaining hp hpmod
    rintro t rfl hr
    exact h t hp hn hr

/-- H2 has the same remaining indices and keeps its cofactor hypothesis. -/
theorem h2_iff_factored_index :
    H2 ↔ ∀ t : ℕ, (1 + 278460*t).Prime → ¬ ((1 + 278460*t + 4) / 5).Prime →
      TwelveQuotientsNeutral (1 + 278460*t) → Residual t →
      HasSierpinskiDecomposition (1 + 278460*t) := by
  rw [SierpinskiTwelveQuotients.h2_iff_twelve_quotients_neutral]
  constructor
  · intro h t hp hc hn _
    exact h _ hp (by omega) hc hn
  · intro h p hp hpmod hc hn
    apply of_remaining hp hpmod
    rintro t rfl hr
    exact h t hp hc hn hr

#print axioms decomposition_of_semiprime_index
#print axioms decomposition_of_prime_power_index
#print axioms universal_iff_factored_index
#print axioms h2_iff_factored_index

end SierpinskiFactoredIndexReduction
