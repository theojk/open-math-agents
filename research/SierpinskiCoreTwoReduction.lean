import SierpinskiExact29Reduction
import SierpinskiFixedCoreLinear

/-! Reduce official H2 to the part of the exact offset-29 remainder for which
the fixed multiplier two supplies no Type I divisor. -/

namespace SierpinskiCoreTwoReduction

open SierpinskiEgyptianFractionConjecture (HasSierpinskiDecomposition)
open OMA.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R1 (H2)
open SierpinskiIndex24150 (IndexResidue)
open SierpinskiExact29Reduction (Miss29)

attribute [local irreducible] SierpinskiIndex24150.IndexResidue
  SierpinskiIndex4830Reduction.IndexResidue

/-- For every positive index the first divisor test at multiplier two fails. -/
def MissCoreTwo (p : ℕ) : Prop :=
  ¬ ∃ n g : ℕ, 0 < n ∧ 0 < g ∧ g ∣ 10 * n ^ 2 + 1 ∧ 10 * n ∣ p + g

theorem decomposition_of_not_miss {p : ℕ} (hp : 0 < p) (h : ¬ MissCoreTwo p) :
    HasSierpinskiDecomposition p := by
  classical
  obtain ⟨n, g, hn, hg, hd, hgap⟩ := Classical.not_not.mp h
  exact SierpinskiFixedCoreLinear.hasSierpinskiDecomposition
    (k := 2) (n := n) (p := p) (g := g) (by decide) hn hp hg hd hgap

/-- The full official problem H2 with the paired-offset filters and the
fixed-multiplier-two divisor construction removed from its remainder. -/
theorem h2_iff_remaining_residues :
    H2 ↔ ∀ t : ℕ, (1 + 278460 * t).Prime → ¬ ((1 + 278460 * t + 4) / 5).Prime →
      SierpinskiTwelveQuotients.TwelveQuotientsNeutral (1 + 278460 * t) →
      4 ≤ t.primeFactorsList.length → SierpinskiPairSupport.HasMinimalTriple t →
      IndexResidue t → Miss29 (1 + 278460 * t) → MissCoreTwo (1 + 278460 * t) →
      HasSierpinskiDecomposition (1 + 278460 * t) := by
  constructor
  · intro h t hp hc hn h4 hs hr hm _
    exact SierpinskiExact29Reduction.h2_iff_remaining_residues.mp h t hp hc hn h4 hs hr hm
  · intro h
    apply SierpinskiExact29Reduction.h2_iff_remaining_residues.mpr
    intro t hp hc hn h4 hs hr hm
    by_cases hmiss : MissCoreTwo (1 + 278460 * t)
    · exact h t hp hc hn h4 hs hr hm hmiss
    · exact decomposition_of_not_miss hp.pos hmiss

#print axioms decomposition_of_not_miss
#print axioms h2_iff_remaining_residues

end SierpinskiCoreTwoReduction
