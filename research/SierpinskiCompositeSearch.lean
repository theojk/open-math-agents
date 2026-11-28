import SierpinskiResidualDivisorSearch
import SierpinskiPrimePivot
import SierpinskiHeadShift
import SierpinskiOffset24

/-! A composite first denominator suffices in the residual case.
Each alternative requires a factor beyond those supplied by the H2 cofactor. -/

namespace SierpinskiCompositeSearch

open SierpinskiResidualDivisorSearch (BoundedDivisor PivotNeutral)
open SierpinskiTwelveQuotients (TwelveQuotientsNeutral)
open SierpinskiOffset29Residual (FurtherResidual)
open SierpinskiEgyptianFractionConjecture (HasSierpinskiDecomposition)
open OMA.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R1 (H2)

/-- Both searches take place at a composite M. In the first alternative the
coprime factors distribute between M and the divisor of M². -/
def CompositeWitness (p : ℕ) : Prop :=
  let A := (p + 4) / 5
  ∃ M : ℕ, 1 < M ∧ ¬ M.Prime ∧ p < 5 * M ∧ 5 * M ≤ 3 * p ∧
    ((∃ u v : ℕ, u.Coprime v ∧ u * v ∣ M ∧ 5 * M - p ∣ u + v ∧ ¬ (u ∣ A ∧ v ∣ A)) ∨
     (∃ d : ℕ, d ∣ M ^ 2 ∧ 5 * M - p ∣ 5 * d + 1 ∧ ¬ d ∣ A ^ 2))

theorem boundedDivisor_iff_compositeWitness {p : ℕ} (hp : p.Prime) (hb : p % 278460 = 1)
    (hn : TwelveQuotientsNeutral p) : BoundedDivisor p ↔ CompositeWitness p := by
  have hp2 := hp.two_le
  have hp5 : 5 < p := by omega
  let A := (p + 4) / 5
  have hA : p + 4 = 5 * A := by dsimp [A]; omega
  have hApos : 0 < A := by omega
  have hhead : ∀ x : ℕ, x ∣ A → x % 4 = 1 :=
    fun x hx => hn.2.1 x (Nat.pos_of_dvd_of_pos hx hApos) hx
  have cop {M : ℕ} (hl : p < 5 * M) (hu : 5 * M ≤ 3 * p) : (5 * M - p).Coprime M := by
    change (5 * M - p).gcd M = 1
    rw [Nat.gcd_sub_left_left_of_dvd M hl.le (Nat.dvd_mul_left M 5)]
    exact hp.coprime_iff_not_dvd.mpr fun h => (by omega : ¬ p ≤ M) (Nat.le_of_dvd (by omega) h)
  have make {M d : ℕ} (hMc : ¬ M.Prime) (hl : p < 5 * M) (hu : 5 * M ≤ 3 * p)
      (hd : d ∣ M ^ 2) (hh : 5 * M - p ∣ M + d ∨ 5 * M - p ∣ 5 * d + 1) : CompositeWitness p := by
    refine ⟨M, by omega, hMc, hl, hu, ?_⟩
    rcases hh with hs | hs
    · obtain ⟨u, v, huv, hprod, hsum⟩ :=
        (SierpinskiHeadShift.first_target_iff_factors (by omega) (cop hl hu)).mp ⟨d, hd, hs⟩
      exact Or.inl ⟨u, v, huv, hprod, hsum,
        SierpinskiHeadShift.first_factors_escape_h2_head hA hhead hl hprod hsum⟩
    · exact Or.inr ⟨d, hd, hs, SierpinskiHeadShift.second_target_not_dvd_h2_head hA hhead hl hd hs⟩
  constructor
  · rintro ⟨M, d, hl, hu, hd, hh⟩
    by_cases hM : M.Prime
    · obtain ⟨N, e, _, hN, hl', hu', hd', hs⟩ :=
        SierpinskiPrimePivot.composite_pivot_of_prime hb hn.1.2.1 hn.1.1.1 hp hp5 hM hl hu hd hh
      exact make hN hl' hu' hd' (Or.inl hs)
    · exact make hM hl hu hd hh
  · rintro ⟨M, _, _, hl, hu, hs | hs⟩
    · obtain ⟨u, v, huv, huvM, hsum, _⟩ := hs
      obtain ⟨d, hd, hh⟩ := (SierpinskiHeadShift.first_target_iff_factors (by omega) (cop hl hu)).mpr
        ⟨u, v, huv, huvM, hsum⟩
      exact ⟨M, d, hl, hu, hd, Or.inl hh⟩
    · obtain ⟨d, hd, hh, _⟩ := hs
      exact ⟨M, d, hl, hu, hd, Or.inr hh⟩

/-- Neither of the offset-24 prime divisor tests succeeds. -/
def Offset24Neutral (p : ℕ) : Prop :=
  ¬ SierpinskiOffset24.PrimeDivisorCriterion ((p + 24) / 5) ∧
  ¬ SierpinskiOffset24.PrimeDivisorCriterion ((24 * p + 1) / 5)

private theorem of_split {p M : ℕ} (hp : 0 < p) (hM : 0 < M)
    (hs : ∃ y z : ℕ, 0 < y ∧ 0 < z ∧ 5 * M * y * z = p * (M * y + M * z + y * z)) :
    HasSierpinskiDecomposition p := by
  obtain ⟨y, z, hy, hz, heq⟩ := hs
  apply (SierpinskiPrimeNormalForm.hasSierpinskiDecomposition_iff_decomposition hp).mpr
  exact ⟨M, y, z, hM, hy, hz, by simpa only [SierpinskiPrimeNormalForm.Decomposition,
    Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using heq⟩

private theorem offset24Neutral_of_no_decomposition {p : ℕ} (hp : p.Prime) (hb : p % 278460 = 1)
    (hno : ¬ HasSierpinskiDecomposition p) : Offset24Neutral p := by
  constructor
  · exact fun h => hno (of_split (M := (p + 24) / 5) hp.pos (by omega)
      ((SierpinskiOffset24.fixed_denominator_iff_prime_divisors hp hb).mpr h))
  · intro hc
    let N := (24 * p + 1) / 5
    have hnum : 5 * N = 24 * p + 1 := by dsimp [N]; omega
    have hNp : 0 < N := by have := hp.two_le; omega
    obtain ⟨y, z, hy, hz, he⟩ := (SierpinskiOffset24.typeI_iff_prime_divisors (by omega : p % 5 = 1)).mpr hc
    change 24 * y * z = N * (y + z) at he
    apply hno
    apply of_split hp.pos (Nat.mul_pos hp.pos hNp)
    refine ⟨y, z, hy, hz, ?_⟩
    calc
      5 * (p * N) * y * z = p * (5 * N * (y * z)) := by ring1
      _ = p * (p * (24 * y * z) + y * z) := by rw [hnum]; ring1
      _ = _ := by rw [he]; ring1

private theorem boundedDivisor_iff_neutral {p : ℕ} (hp : p.Prime) (hb : p % 278460 = 1)
    (hn : TwelveQuotientsNeutral p) : BoundedDivisor p ↔ (Offset24Neutral p → CompositeWitness p) := by
  have h := boundedDivisor_iff_compositeWitness hp hb hn
  constructor
  · exact fun hB _ => h.mp hB
  · intro hc
    by_contra hno
    have hD := SierpinskiResidualDivisorSearch.decomposition_iff_boundedDivisor hp
      (show 5 < p by have := hp.two_le; omega)
    exact hno (h.mpr (hc (offset24Neutral_of_no_decomposition hp hb fun hd => hno (hD.mp hd))))

theorem universal_iff_composite_search :
    (type_of% @SierpinskiEgyptianFractionConjecture.sierpinski_egyptian_fraction_conjecture) ↔
    ∀ p : ℕ, p.Prime → p % 278460 = 1 → TwelveQuotientsNeutral p → FurtherResidual p →
      PivotNeutral p → Offset24Neutral p → CompositeWitness p := by
  rw [SierpinskiResidualDivisorSearch.universal_iff_residual_divisor]
  constructor
  · exact fun h p hp hb hn hf ht => (boundedDivisor_iff_neutral hp hb hn).mp (h p hp hb hn hf ht)
  · exact fun h p hp hb hn hf ht => (boundedDivisor_iff_neutral hp hb hn).mpr (h p hp hb hn hf ht)

theorem h2_iff_composite_search :
    H2 ↔ ∀ p : ℕ, p.Prime → p % 278460 = 1 → ¬ ((p + 4) / 5).Prime →
      TwelveQuotientsNeutral p → FurtherResidual p → PivotNeutral p → Offset24Neutral p → CompositeWitness p := by
  rw [SierpinskiResidualDivisorSearch.h2_iff_residual_divisor]
  constructor
  · exact fun h p hp hb ha hn hf ht => (boundedDivisor_iff_neutral hp hb hn).mp (h p hp hb ha hn hf ht)
  · exact fun h p hp hb ha hn hf ht => (boundedDivisor_iff_neutral hp hb hn).mpr (h p hp hb ha hn hf ht)

#print axioms boundedDivisor_iff_compositeWitness
#print axioms universal_iff_composite_search
#print axioms h2_iff_composite_search

end SierpinskiCompositeSearch
