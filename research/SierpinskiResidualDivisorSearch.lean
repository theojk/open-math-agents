import SierpinskiBoundedPivot
import SierpinskiPivotResidues
import SierpinskiOffset29Residual
import SierpinskiOffset34

/-! A finite divisor statement for the remaining prime cases of the official conjecture. -/

namespace SierpinskiResidualDivisorSearch

open SierpinskiEgyptianFractionConjecture (HasSierpinskiDecomposition)
open SierpinskiPrimeNormalForm (Decomposition hasSierpinskiDecomposition_iff_decomposition
  hasSierpinskiDecomposition_iff_normalForm)
open SierpinskiOffset29Residual (FurtherResidual universal_iff_further_residual h2_iff_further_residual)
open SierpinskiTwelveQuotients (TwelveQuotientsNeutral)
open OMA.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R1 (H2)

/-- A divisor of M² certifies an offset from one of two integers depending only on M and d. -/
def BoundedDivisor (p : ℕ) : Prop :=
  ∃ M d : ℕ, p < 5 * M ∧ 5 * M ≤ 3 * p ∧ d ∣ M ^ 2 ∧
    (5 * M - p ∣ M + d ∨ 5 * M - p ∣ 5 * d + 1)

theorem decomposition_iff_boundedDivisor {p : ℕ} (hp : p.Prime) (hp5 : 5 < p) :
    HasSierpinskiDecomposition p ↔ BoundedDivisor p := by
  rw [SierpinskiBoundedPivot.hasSierpinskiDecomposition_iff_bounded_pivot hp hp5]
  have convert {M : ℕ} (hm : 0 < M) (hl : p < 5 * M) (hu : 5 * M ≤ 3 * p) :
      SierpinskiFixedDenominator.HasDivisor (5 * M - p) (M ^ 2) (p * M) ↔
        ∃ d : ℕ, d ∣ M ^ 2 ∧ 5 * M - p ∣ 5 * d + 1 := by
    apply SierpinskiFixedDenominator.second_target_iff _ (by omega)
    change (5 * M - p).gcd M = 1
    rw [Nat.gcd_sub_left_left_of_dvd M hl.le (Nat.dvd_mul_left M 5)]
    exact hp.coprime_iff_not_dvd.mpr fun hd => (by omega : ¬ p ≤ M) (Nat.le_of_dvd hm hd)
  constructor
  · rintro ⟨M, hm, hl, hu, h | h⟩
    · obtain ⟨d, hd, hsum⟩ := h
      exact ⟨M, d, hl, hu, hd, Or.inl hsum⟩
    · obtain ⟨d, hd, hsum⟩ := (convert hm hl hu).mp h
      exact ⟨M, d, hl, hu, hd, Or.inr hsum⟩
  · rintro ⟨M, d, hl, hu, hd, h | h⟩
    · exact ⟨M, by omega, hl, hu, Or.inl ⟨d, hd, h⟩⟩
    · exact ⟨M, by omega, hl, hu, Or.inr ((convert (by omega) hl hu).mpr ⟨d, hd, h⟩)⟩

/-- Prime residues and the two offset-34 quotient conditions. -/
def PivotNeutral (p : ℕ) : Prop :=
  p % 19 ∈ SierpinskiPivotResidues.exceptional19 ∧
  p % 29 ∈ SierpinskiPivotResidues.exceptional29 ∧
  (∀ d, d ∣ SierpinskiOffset34.typeIQuotient p → d % 34 ∈ SierpinskiOffset34.badResidues) ∧
  (∀ d, d ∣ SierpinskiOffset34.typeIIQuotient p → d % 34 ∈ SierpinskiOffset34.badResidues)

private theorem of_split {p M : ℕ} (hp : 0 < p) (hM : 0 < M)
    (hs : ∃ y z : ℕ, 0 < y ∧ 0 < z ∧ 5 * M * y * z = p * (M * y + M * z + y * z)) :
    HasSierpinskiDecomposition p := by
  obtain ⟨y, z, hy, hz, he⟩ := hs
  apply (hasSierpinskiDecomposition_iff_decomposition hp).mpr
  exact ⟨M, y, z, hM, hy, hz, by simpa only [Decomposition, Nat.add_comm, Nat.add_left_comm,
    Nat.add_assoc] using he⟩

theorem decomposition_iff_test_neutral {p : ℕ} (hp : p.Prime) (hbase : p % 278460 = 1) :
    HasSierpinskiDecomposition p ↔ (PivotNeutral p → BoundedDivisor p) := by
  have hp5 : 5 < p := by have := hp.two_le; omega
  constructor
  · exact fun h _ => (decomposition_iff_boundedDivisor hp hp5).mp h
  · intro hall
    by_contra hno
    apply hno
    apply (decomposition_iff_boundedDivisor hp hp5).mpr
    apply hall
    refine ⟨?_, ?_, ?_, ?_⟩
    · by_contra h
      exact hno (of_split (M := (p + 19) / 5) hp.pos (by omega) (SierpinskiPivotResidues.fixed19 hp hbase h))
    · by_contra h
      exact hno (of_split (M := (p + 29) / 5) hp.pos (by omega) (SierpinskiPivotResidues.fixed29 hp hbase h))
    · intro d hd
      by_contra h
      exact hno ((hasSierpinskiDecomposition_iff_normalForm hp hp5).mpr
        (SierpinskiOffset34.normalForm_of_typeIDivisor hbase hd h))
    · intro d hd
      by_contra h
      exact hno ((hasSierpinskiDecomposition_iff_normalForm hp hp5).mpr
        (SierpinskiOffset34.normalForm_of_typeIIDivisor hbase hd h))

theorem universal_iff_residual_divisor :
    (type_of% @SierpinskiEgyptianFractionConjecture.sierpinski_egyptian_fraction_conjecture) ↔
    ∀ p : ℕ, p.Prime → p % 278460 = 1 → TwelveQuotientsNeutral p → FurtherResidual p →
      PivotNeutral p → BoundedDivisor p := by
  rw [universal_iff_further_residual]
  constructor
  · exact fun h p hp hb ht hf => (decomposition_iff_test_neutral hp hb).mp (h p hp hb ht hf)
  · exact fun h p hp hb ht hf => (decomposition_iff_test_neutral hp hb).mpr (h p hp hb ht hf)

theorem h2_iff_residual_divisor :
    H2 ↔ ∀ p : ℕ, p.Prime → p % 278460 = 1 → ¬ ((p + 4) / 5).Prime →
      TwelveQuotientsNeutral p → FurtherResidual p → PivotNeutral p → BoundedDivisor p := by
  rw [h2_iff_further_residual]
  constructor
  · exact fun h p hp hb hc ht hf => (decomposition_iff_test_neutral hp hb).mp (h p hp hb hc ht hf)
  · exact fun h p hp hb hc ht hf => (decomposition_iff_test_neutral hp hb).mpr (h p hp hb hc ht hf)

#print axioms decomposition_iff_boundedDivisor
#print axioms universal_iff_residual_divisor
#print axioms h2_iff_residual_divisor

end SierpinskiResidualDivisorSearch
