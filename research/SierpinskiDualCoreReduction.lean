import SierpinskiCoreTwoReduction
import SierpinskiDualCore
import SierpinskiDualPaired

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
  ∃ n : ℕ, 0 < n ∧ 5 * n ^ 3 ≤ 6 * p ∧
    ((∃ f h : ℕ, 0 < f ∧ 0 < h ∧ f * h = p + (5 * n) * n ∧ 5 * n ∣ f + 1) ∨
     (∃ f h : ℕ, 0 < f ∧ 0 < h ∧ f * h = (5 * n) * p * n + 1 ∧ 5 * n ∣ f + 1) ∨
     (∃ a b : ℕ, 0 < a ∧ 0 < b ∧ 5 * a * b = p + n ∧ n ∣ a + b))

theorem decomposition_of_hit {p : ℕ} (hp : 0 < p) (h : SmallSquareHit p) :
    HasSierpinskiDecomposition p := by
  obtain ⟨n, hn, _, hh⟩ := h
  obtain ⟨a, b, c, g, ha, hb, hc, _, hgap, hsum⟩ :=
    SierpinskiDualCore.parameters_of_paired_hit (k := 1) (by decide) hn hp
      (by simpa only [Nat.mul_one] using hh)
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

#print axioms decomposition_of_hit
#print axioms h2_iff_remaining_residues

end SierpinskiDualCoreReduction
