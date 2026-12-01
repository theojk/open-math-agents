import SierpinskiIndex115
import SierpinskiIndex345
import SierpinskiPairSupportReduction

/-! Primes `1 + 278460 * t` without a Sierpiński decomposition have
`t mod 345` in twelve listed classes.  Uses
`SierpinskiIndex115.normalForm_or_index115`,
`SierpinskiIndex345.normalForm_or_index345` and
`SierpinskiPairSupport.hasMinimalTriple_of_no_decomposition`. -/

namespace SierpinskiIndex345Reduction

open SierpinskiEgyptianFractionConjecture (HasSierpinskiDecomposition)

/-- The twelve remaining index classes modulo 345. -/
def IndexResidue (t : ℕ) : Prop :=
  t % 345 ∈ ([0, 20, 23, 87, 115, 135, 138, 207, 230, 250, 253, 342] : List ℕ)

theorem residue_of_no_decomposition {t : ℕ} (hp : (1 + 278460 * t).Prime)
    (hno : ¬ HasSierpinskiDecomposition (1 + 278460 * t)) : IndexResidue t := by
  have support := SierpinskiPairSupport.hasMinimalTriple_of_no_decomposition hp hno
  have hn : ¬ SierpinskiFiveCofactor.NormalForm (1 + 278460 * t) := fun h =>
    hno ((SierpinskiPrimeNormalForm.hasSierpinskiDecomposition_iff_decomposition hp.pos).mpr
      (SierpinskiPrimeNormalForm.decomposition_of_normalForm hp.pos h))
  have h115 := (SierpinskiIndex115.normalForm_or_index115 hp).resolve_left hn
  exact (SierpinskiIndex345.normalForm_or_index345 support h115).resolve_left hn

/-- H2 with the index additionally restricted to twelve classes modulo 345. -/
theorem h2_iff_twelve_classes :
    OMA.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R1.H2 ↔
      ∀ t : ℕ, (1 + 278460 * t).Prime → ¬ ((1 + 278460 * t + 4) / 5).Prime →
        SierpinskiTwelveQuotients.TwelveQuotientsNeutral (1 + 278460 * t) →
        4 ≤ t.primeFactorsList.length → SierpinskiPairSupport.HasMinimalTriple t →
        IndexResidue t → HasSierpinskiDecomposition (1 + 278460 * t) := by
  rw [SierpinskiPairSupportReduction.h2_iff_pair_support]
  constructor
  · intro h t hp hc hn h4 hs _
    exact h t hp hc hn h4 hs
  · intro h t hp hc hn h4 hs
    by_contra hf
    exact hf (h t hp hc hn h4 hs (residue_of_no_decomposition hp hf))

#print axioms residue_of_no_decomposition
#print axioms h2_iff_twelve_classes

end SierpinskiIndex345Reduction
