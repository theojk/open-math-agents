import SierpinskiIndex24150Reduction
import SierpinskiPivot29SingleTarget

/-! The official H2 with both exact offset-29 divisor tests applied. -/

namespace SierpinskiExact29Reduction

open SierpinskiEgyptianFractionConjecture (HasSierpinskiDecomposition)
open OMA.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R1 (H2)
open SierpinskiIndex24150 (IndexResidue)
open SierpinskiPrimeNormalForm
  (Decomposition decomposition_of_normalForm hasSierpinskiDecomposition_iff_decomposition)

attribute [local irreducible] SierpinskiIndex24150.IndexResidue
  SierpinskiIndex4830Reduction.IndexResidue

/-- Both offset-29 square-divisor tests fail. -/
def Miss29 (p : ℕ) : Prop :=
  (¬ ∃ d : ℕ, d ∣ ((29 * p + 1) / 5) ^ 2 ∧ 29 ∣ d + (29 * p + 1) / 5) ∧
  (¬ ∃ e : ℕ, e ∣ ((p + 29) / 5) ^ 2 ∧ 29 ∣ 5 * e + 1)

/-- Either offset-29 hit gives a decomposition in the official rational predicate. -/
theorem decomposition_of_not_miss29 {p : ℕ} (hp : p.Prime) (hpmod : p % 278460 = 1)
    (hmiss : ¬ Miss29 p) : HasSierpinskiDecomposition p := by
  have hp30 : p % 30 = 1 := by
    rw [← Nat.mod_mod_of_dvd p (by decide : 30 ∣ 278460), hpmod]
  have hp5 : p % 5 = 1 := by omega
  have ofDecomposition := (hasSierpinskiDecomposition_iff_decomposition hp.pos).mpr
  by_contra hno
  apply hmiss
  constructor
  · rintro ⟨d, hd, hsum⟩
    let n := (29 * p + 1) / 5
    have hn : 5 * n = 29 * p + 1 := by dsimp [n]; omega
    have hn_pos : 0 < n := by omega
    have hcop : Nat.Coprime 29 n := by
      apply (show Nat.Prime 29 by decide).coprime_iff_not_dvd.mpr
      rintro ⟨a, ha⟩
      omega
    obtain ⟨r, s, hr, hs, hk, hrs, hnum⟩ :=
      (SierpinskiCenteredDivisor.normalFormWitness_iff hn_pos hcop hn).mpr ⟨d, hd, hsum⟩
    exact hno (ofDecomposition (decomposition_of_normalForm hp.pos
      ⟨r, s, 29, hr, hs, hk, hrs, Or.inr (by simpa only [Nat.mul_comm p 29] using hnum)⟩))
  · rintro ⟨e, he, hsum⟩
    let W := (p + 29) / 30
    have hW : p + 29 = 30 * W := by dsimp [W]; omega
    have hM : (p + 29) / 5 = 6 * W := by omega
    rw [hM] at he
    obtain ⟨y, z, hy, hz, heq⟩ :=
      (SierpinskiPivot29SingleTarget.fixed_denominator_iff_single_target hp hW).mpr ⟨e, he, hsum⟩
    apply hno (ofDecomposition ⟨6 * W, y, z, by omega, hy, hz, ?_⟩)
    simpa only [Decomposition, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using heq

/-- The 260-class reduction of H2 only needs primes for which both tests fail. -/
theorem h2_iff_remaining_residues :
    H2 ↔ ∀ t : ℕ, (1 + 278460 * t).Prime → ¬ ((1 + 278460 * t + 4) / 5).Prime →
      SierpinskiTwelveQuotients.TwelveQuotientsNeutral (1 + 278460 * t) →
      4 ≤ t.primeFactorsList.length → SierpinskiPairSupport.HasMinimalTriple t →
      IndexResidue t → Miss29 (1 + 278460 * t) → HasSierpinskiDecomposition (1 + 278460 * t) := by
  constructor
  · intro h t hp hc hn h4 hs hr _
    exact SierpinskiIndex24150Reduction.h2_iff_remaining_residues.mp h t hp hc hn h4 hs hr
  · intro h
    apply SierpinskiIndex24150Reduction.h2_iff_remaining_residues.mpr
    intro t hp hc hn h4 hs hr
    by_cases hm : Miss29 (1 + 278460 * t)
    · exact h t hp hc hn h4 hs hr hm
    · exact decomposition_of_not_miss29 hp (by omega) hm

#print axioms decomposition_of_not_miss29
#print axioms h2_iff_remaining_residues

end SierpinskiExact29Reduction
