import SierpinskiIndex24150
import SierpinskiIndex4830Reduction

/-! The official H2 restricted to the 260 classes modulo 24150. -/

namespace SierpinskiIndex24150Reduction

open SierpinskiEgyptianFractionConjecture (HasSierpinskiDecomposition)
open OMA.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R1 (H2)
open SierpinskiIndex24150 (Hits IndexResidue indexResidue_iff normalForm_of_hit)

-- Transport the proven residue predicates without unfolding their finite tables.
attribute [local irreducible] SierpinskiIndex24150.IndexResidue
  SierpinskiIndex4830Reduction.IndexResidue SierpinskiIndex24150.Hits

theorem decomposition_of_hit {t : ℕ} (h : Hits t) :
    HasSierpinskiDecomposition (1 + 278460 * t) := by
  have hp : 0 < 1 + 278460 * t := by omega
  exact (SierpinskiPrimeNormalForm.hasSierpinskiDecomposition_iff_decomposition hp).mpr
    (SierpinskiPrimeNormalForm.decomposition_of_normalForm hp (normalForm_of_hit h))

theorem residue_of_no_decomposition {t : ℕ} (hp : (1 + 278460 * t).Prime)
    (hno : ¬ HasSierpinskiDecomposition (1 + 278460 * t)) : IndexResidue t :=
  (indexResidue_iff (t := t)).mpr
    ⟨SierpinskiIndex4830Reduction.residue_of_no_decomposition (t := t) hp hno,
      fun h => hno (decomposition_of_hit (t := t) h)⟩

theorem h2_iff_remaining_residues :
    H2 ↔ ∀ t : ℕ, (1 + 278460 * t).Prime → ¬ ((1 + 278460 * t + 4) / 5).Prime →
      SierpinskiTwelveQuotients.TwelveQuotientsNeutral (1 + 278460 * t) →
      4 ≤ t.primeFactorsList.length → SierpinskiPairSupport.HasMinimalTriple t →
      IndexResidue t → HasSierpinskiDecomposition (1 + 278460 * t) := by
  constructor
  · intro h t hp hc hn h4 hs hr
    exact SierpinskiIndex4830Reduction.h2_iff_remaining_residues.mp h t hp hc hn h4 hs
      (((indexResidue_iff (t := t)).mp hr).1)
  · intro h
    apply SierpinskiIndex4830Reduction.h2_iff_remaining_residues.mpr
    intro t hp hc hn h4 hs _
    exact Classical.byContradiction fun hno =>
      hno (h t hp hc hn h4 hs (residue_of_no_decomposition (t := t) hp hno))

#print axioms decomposition_of_hit
#print axioms residue_of_no_decomposition
#print axioms h2_iff_remaining_residues

end SierpinskiIndex24150Reduction
