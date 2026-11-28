import SierpinskiFixedDenominator
import SierpinskiPrimeNormalForm

/-! For prime denominators, the smallest denominator gives a bounded search
using the two fixed-denominator divisor tests. -/

namespace SierpinskiBoundedPivot

open SierpinskiFixedDenominator (HasDivisor fixed_denominator_iff)

private theorem pivot_bounds {p M y z : ℕ}
    (hp : 0 < p) (hM : 0 < M) (hy : 0 < y) (hz : 0 < z)
    (hMy : M ≤ y) (hMz : M ≤ z)
    (heq : 5 * M * y * z = p * (M * y + M * z + y * z)) :
    p < 5 * M ∧ 5 * M ≤ 3 * p := by
  rw [Nat.mul_assoc] at heq
  constructor
  · apply Nat.lt_of_mul_lt_mul_right (a := y * z)
    rw [heq, Nat.mul_add]
    have hpos : 0 < p * (M * y + M * z) :=
      Nat.mul_pos hp (Nat.add_pos_left (Nat.mul_pos hM hy) _)
    omega
  · refine Nat.le_of_mul_le_mul_right ?_ (Nat.mul_pos hy hz)
    rw [heq]
    calc
      _ ≤ p * (z * y + y * z + y * z) := by
        apply Nat.mul_le_mul_left
        exact Nat.add_le_add_right
          (Nat.add_le_add (Nat.mul_le_mul_right y hMz) (Nat.mul_le_mul_right z hMy)) _
      _ = (3 * p) * (y * z) := by ring1

private theorem split_iff_divisors {p M : ℕ}
    (hp : Nat.Prime p) (hp5 : 5 < p) (hM : 0 < M)
    (hl : p < 5 * M) (hu : 5 * M ≤ 3 * p) :
    (∃ y z : ℕ, 0 < y ∧ 0 < z ∧ 5 * M * y * z = p * (M * y + M * z + y * z)) ↔
      HasDivisor (5 * M - p) (M ^ 2) M ∨
        HasDivisor (5 * M - p) (M ^ 2) (p * M) := by
  have hMp : M < p := by omega
  have hpM : p.Coprime M :=
    hp.coprime_iff_not_dvd.mpr fun hd => (Nat.not_le_of_lt hMp) (Nat.le_of_dvd hM hd)
  have hpFive : p.Coprime 5 :=
    hp.coprime_iff_not_dvd.mpr fun hd => (Nat.not_le_of_lt hp5) (Nat.le_of_dvd (by decide) hd)
  have hkp : (5 * M - p).Coprime p :=
    (Nat.coprime_sub_self_left hl.le).mpr (hpFive.mul_right hpM).symm
  have hkM : (5 * M - p).Coprime M := by
    change (5 * M - p).gcd M = 1
    rw [Nat.gcd_sub_left_left_of_dvd M hl.le (Nat.dvd_mul_left M 5)]
    exact hpM
  exact fixed_denominator_iff hp (by omega) hM hkp hkM (by omega)

private theorem decomposition_iff_bounded_pivot {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 < p) :
    (∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 5 * x * y * z = p * (x * y + x * z + y * z)) ↔
      ∃ M : ℕ, 0 < M ∧ p < 5 * M ∧ 5 * M ≤ 3 * p ∧
        (HasDivisor (5 * M - p) (M ^ 2) M ∨
          HasDivisor (5 * M - p) (M ^ 2) (p * M)) := by
  constructor
  · rintro ⟨x, y, z, hx, hy, hz, heq⟩
    have of_smallest {M a b : ℕ} (hM : 0 < M) (ha : 0 < a) (hb : 0 < b)
        (hMa : M ≤ a) (hMb : M ≤ b) (hsplit : 5 * M * a * b = p * (M * a + M * b + a * b)) :
        ∃ M : ℕ, 0 < M ∧ p < 5 * M ∧ 5 * M ≤ 3 * p ∧
          (HasDivisor (5 * M - p) (M ^ 2) M ∨
            HasDivisor (5 * M - p) (M ^ 2) (p * M)) := by
      obtain ⟨hl, hu⟩ := pivot_bounds hp.pos hM ha hb hMa hMb hsplit
      exact ⟨M, hM, hl, hu, (split_iff_divisors hp hp5 hM hl hu).mp ⟨a, b, ha, hb, hsplit⟩⟩
    by_cases hminX : x ≤ y ∧ x ≤ z
    · exact of_smallest hx hy hz hminX.1 hminX.2 heq
    by_cases hminY : y ≤ z ∧ y ≤ x
    · refine of_smallest hy hz hx hminY.1 hminY.2 ?_
      simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc,
        Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using heq
    · refine of_smallest hz hx hy (by omega) (by omega) ?_
      simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc,
        Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using heq
  · rintro ⟨M, hM, hl, hu, hd⟩
    obtain ⟨y, z, hy, hz, heq⟩ := (split_iff_divisors hp hp5 hM hl hu).mpr hd
    exact ⟨M, y, z, hM, hy, hz, heq⟩

open SierpinskiEgyptianFractionConjecture (HasSierpinskiDecomposition)
open SierpinskiPrimeNormalForm (Decomposition hasSierpinskiDecomposition_iff_decomposition)

/-- For a prime above five, a decomposition exists exactly when a bounded
first denominator satisfies either divisor test. -/
theorem hasSierpinskiDecomposition_iff_bounded_pivot {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 < p) :
    HasSierpinskiDecomposition p ↔
      ∃ M : ℕ, 0 < M ∧ p < 5 * M ∧ 5 * M ≤ 3 * p ∧
        (HasDivisor (5 * M - p) (M ^ 2) M ∨
          HasDivisor (5 * M - p) (M ^ 2) (p * M)) := by
  rw [hasSierpinskiDecomposition_iff_decomposition hp.pos]
  simpa only [Decomposition, Nat.add_left_comm, Nat.add_comm, Nat.add_assoc]
    using decomposition_iff_bounded_pivot hp hp5

#print axioms hasSierpinskiDecomposition_iff_bounded_pivot

end SierpinskiBoundedPivot
