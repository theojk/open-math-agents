import SierpinskiCoreTwoReduction
import SierpinskiDualCore
import SierpinskiDualNormalize

/-! Reduce official H2 to the primes missed by the bounded square-product criterion. -/

namespace SierpinskiDualCoreReduction

open SierpinskiEgyptianFractionConjecture (HasSierpinskiDecomposition)
open OMA.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R1 (H2)
open SierpinskiIndex24150 (IndexResidue)
open SierpinskiExact29Reduction (Miss29)
open SierpinskiCoreTwoReduction (MissCoreTwo)

attribute [local irreducible] SierpinskiIndex24150.IndexResidue
  SierpinskiIndex4830Reduction.IndexResidue

/-- The three divisor tests up to the cube-root bound for square denominator product. -/
def SmallSquareHit (p : ℕ) : Prop :=
  SierpinskiDualCore.BoundedPairedHit 1 p

/-- On primes other than five the filter recognizes every decomposition with square product. -/
theorem hit_iff_square_product {p : ℕ} (hp : p.Prime) (hp5 : ¬ p ∣ 5) :
    SmallSquareHit p ↔ ∃ x y z w : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
      5*x*y*z=p*(x*y+x*z+y*z) ∧ x*y*z=w^2 := by
  have hm : Squarefree (p * 1) := by simpa only [Nat.mul_one] using hp.squarefree
  simpa only [SmallSquareHit, Nat.one_mul] using
    (SierpinskiDualCore.square_product_iff_bounded_paired_hit hp hp5 hm).symm

theorem decomposition_of_hit {p : ℕ} (hp : 0 < p) (h : SmallSquareHit p) :
    HasSierpinskiDecomposition p := by
  obtain ⟨a, b, c, g, ha, hb, hc, _, hgap, hsum⟩ :=
    (SierpinskiDualCore.parameters_iff_bounded_paired_hit (k := 1) (by decide) hp).mpr h
  exact SierpinskiDualCore.hasSierpinskiDecomposition (k := 1)
    (by decide) ha hb hc hp hgap hsum

/-- Official H2 reduced further to the simultaneous failure of all three bounded tests. -/
theorem h2_iff_remaining_residues :
    H2 ↔ ∀ t : ℕ, (1 + 278460 * t).Prime → ¬ ((1 + 278460 * t + 4) / 5).Prime →
      SierpinskiTwelveQuotients.TwelveQuotientsNeutral (1 + 278460 * t) →
      4 ≤ t.primeFactorsList.length → SierpinskiPairSupport.HasMinimalTriple t →
      IndexResidue t → Miss29 (1 + 278460 * t) → MissCoreTwo (1 + 278460 * t) →
      ¬ SmallSquareHit (1 + 278460 * t) → HasSierpinskiDecomposition (1 + 278460 * t) := by
  constructor
  · intro h t hp hc hn h4 hs hr hm htwo _
    exact SierpinskiCoreTwoReduction.h2_iff_remaining_residues.mp h t hp hc hn h4 hs hr hm htwo
  · intro h
    apply SierpinskiCoreTwoReduction.h2_iff_remaining_residues.mpr
    intro t hp hc hn h4 hs hr hm htwo
    by_cases hh : SmallSquareHit (1 + 278460 * t)
    · exact decomposition_of_hit hp.pos hh
    · exact h t hp hc hn h4 hs hr hm htwo hh

#print axioms hit_iff_square_product
#print axioms decomposition_of_hit
#print axioms h2_iff_remaining_residues

end SierpinskiDualCoreReduction
