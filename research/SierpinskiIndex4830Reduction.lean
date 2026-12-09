import SierpinskiIndex4830Arithmetic
import SierpinskiIndex345Reduction
import SierpinskiOddSeven

/-! The twelve classes modulo 345, after applying the five global rows in
`SierpinskiOddSeven`, leave 82 classes modulo 4830 for the official H2. -/

namespace SierpinskiIndex4830Reduction

open SierpinskiEgyptianFractionConjecture (HasSierpinskiDecomposition)
open OMA.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R1 (H2)

theorem mem_remainingResidues_iff {r : ℕ} :
    r ∈ remainingResidues ↔ r < 4830 ∧ SierpinskiIndex345Reduction.IndexResidue r ∧
      ¬ (r % 7 ∈ ([3, 4, 5] : List ℕ) ∨ r % 14 = 1 ∨ r % 805 = 317) :=
  mem_remainingResidues_iff_base

theorem indexResidue_iff {t : ℕ} :
    IndexResidue t ↔ SierpinskiIndex345Reduction.IndexResidue t ∧
      ¬ (t % 7 ∈ ([3, 4, 5] : List ℕ) ∨ t % 14 = 1 ∨ t % 805 = 317) :=
  indexResidue_iff_base

theorem residue_of_no_decomposition {t : ℕ} (hp : (1 + 278460 * t).Prime)
    (hno : ¬ HasSierpinskiDecomposition (1 + 278460 * t)) : IndexResidue t := by
  refine indexResidue_iff.mpr
    ⟨SierpinskiIndex345Reduction.residue_of_no_decomposition hp hno, ?_⟩
  intro hr
  exact hno ((SierpinskiPrimeNormalForm.hasSierpinskiDecomposition_iff_decomposition hp.pos).mpr
    (SierpinskiPrimeNormalForm.decomposition_of_normalForm hp.pos
      (SierpinskiOddSeven.normalForm_of_row hr)))

/-- H2 restricted to the 82 classes modulo 4830, with its earlier hypotheses. -/
theorem h2_iff_remaining_residues :
    H2 ↔ ∀ t : ℕ, (1 + 278460 * t).Prime → ¬ ((1 + 278460 * t + 4) / 5).Prime →
      SierpinskiTwelveQuotients.TwelveQuotientsNeutral (1 + 278460 * t) →
      4 ≤ t.primeFactorsList.length → SierpinskiPairSupport.HasMinimalTriple t →
      IndexResidue t → HasSierpinskiDecomposition (1 + 278460 * t) := by
  rw [SierpinskiIndex345Reduction.h2_iff_twelve_classes]
  constructor
  · intro h t hp hc hn h4 hs hr
    exact h t hp hc hn h4 hs (indexResidue_iff.mp hr).1
  · intro h t hp hc hn h4 hs _
    by_contra hf
    exact hf (h t hp hc hn h4 hs (residue_of_no_decomposition hp hf))

#print axioms residue_of_no_decomposition
#print axioms h2_iff_remaining_residues

end SierpinskiIndex4830Reduction
