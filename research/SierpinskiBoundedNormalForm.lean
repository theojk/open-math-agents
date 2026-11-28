import SierpinskiPrimeNormalForm

/-! The prime normal form with explicit positive quotients and bounds on the
smaller of the two ratio parameters. -/

namespace SierpinskiBoundedNormalForm

open SierpinskiEgyptianFractionConjecture (HasSierpinskiDecomposition)
open SierpinskiPrimeNormalForm (NormalForm hasSierpinskiDecomposition_iff_normalForm)

/-- The two expanded branches, ordered so that `r ≤ s`. -/
def BoundedNormalForm (p : ℕ) : Prop :=
  ∃ r s k h w : ℕ, 0 < r ∧ 0 < s ∧ 0 < k ∧ 0 < h ∧ 0 < w ∧ r ≤ s ∧
    r + s = k * h ∧
    ((5 * w * r * s = p + k ∧ 3 * w * r * h * k ≤ 2 * p) ∨
      (5 * w * r * s = p * k + 1 ∧ 5 * w * h * r ≤ 2 * p + 2))

/-- In the second branch, the coefficient of `s` exceeds `p` because
`(5 * w * h * r) * s = p * s + (p * r + h)`. -/
theorem secondBranch_lowerBound {p r s k h w : ℕ} (hh : 0 < h)
    (hsum : r + s = k * h) (heq : 5 * w * r * s = p * k + 1) :
    p < 5 * w * h * r := by
  apply Nat.lt_of_mul_lt_mul_right (a := s)
  calc
    p * s < p * s + (p * r + h) := by omega
    _ = p * (r + s) + h := by ring
    _ = (p * k + 1) * h := by rw [hsum]; ring
    _ = (5 * w * h * r) * s := by rw [← heq]; ring

private theorem bounded_of_ordered {p r s k : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hk : 0 < k) (hrs : r ≤ s) (hsum : k ∣ r + s)
    (hd : 5 * r * s ∣ p + k ∨ 5 * r * s ∣ p * k + 1) : BoundedNormalForm p := by
  obtain ⟨h, hsum⟩ := hsum
  have hh : 0 < h := Nat.pos_of_ne_zero (by
    rintro rfl
    simp at hsum
    omega)
  have hkh : k * h ≤ 2 * s := by omega
  rcases hd with ⟨w, hw⟩ | ⟨w, hw⟩
  · have hwpos : 0 < w := Nat.pos_of_ne_zero (by
      rintro rfl
      simp at hw
      omega)
    have heq : 5 * w * r * s = p + k := by rw [hw]; ring
    have hfive : 5 * (w * r * h * k) ≤ 2 * (p + k) := calc
      _ = (5 * w * r) * (k * h) := by ring
      _ ≤ (5 * w * r) * (2 * s) := Nat.mul_le_mul_left _ hkh
      _ = 2 * (p + k) := by rw [← heq]; ring
    have hwrh : 0 < w * r * h := by positivity
    have hkle : k ≤ w * r * h * k := by
      simpa using Nat.mul_le_mul_right k hwrh
    have hbound : 3 * (w * r * h * k) ≤ 2 * p := by omega
    exact ⟨r, s, k, h, w, hr, hs, hk, hh, hwpos, hrs, hsum,
      Or.inl ⟨heq, by simpa only [mul_assoc] using hbound⟩⟩
  · have hwpos : 0 < w := Nat.pos_of_ne_zero (by
      rintro rfl
      simp at hw)
    have heq : 5 * w * r * s = p * k + 1 := by rw [hw]; ring
    have hhle : h ≤ k * h := by
      simpa using Nat.mul_le_mul_right h (show 1 ≤ k by omega)
    have hbound : 5 * w * h * r ≤ 2 * p + 2 := by
      apply Nat.le_of_mul_le_mul_right _ hs
      calc
        (5 * w * h * r) * s = (p * k + 1) * h := by rw [← heq]; ring
        _ = p * (k * h) + h := by ring
        _ ≤ p * (2 * s) + 2 * s :=
          Nat.add_le_add (Nat.mul_le_mul_left p hkh) (hhle.trans hkh)
        _ = (2 * p + 2) * s := by ring
    exact ⟨r, s, k, h, w, hr, hs, hk, hh, hwpos, hrs, hsum, Or.inr ⟨heq, hbound⟩⟩

/-- Expanding the divisibilities and ordering the ratio parameters gives both
branch bounds for every positive quotient `w`. -/
theorem normalForm_iff_boundedNormalForm {p : ℕ} : NormalForm p ↔ BoundedNormalForm p := by
  constructor
  · rintro ⟨r, s, k, hr, hs, hk, hsum, hd⟩
    rcases le_total r s with hrs | hsr
    · exact bounded_of_ordered hr hs hk hrs hsum hd
    · exact bounded_of_ordered hs hr hk hsr (by simpa only [add_comm s r] using hsum)
        (by simpa only [mul_right_comm 5 s r] using hd)
  · rintro ⟨r, s, k, h, w, hr, hs, hk, _, _, _, hsum, hd⟩
    refine ⟨r, s, k, hr, hs, hk, ⟨h, hsum⟩, ?_⟩
    rcases hd with ⟨heq, _⟩ | ⟨heq, _⟩
    · exact Or.inl ⟨w, by rw [← heq]; ring⟩
    · exact Or.inr ⟨w, by rw [← heq]; ring⟩

/-- For primes above five, the bounded normal form is equivalent to the
official rational decomposition predicate. -/
theorem hasSierpinskiDecomposition_iff_boundedNormalForm {p : ℕ}
    (hp : Nat.Prime p) (hp5 : 5 < p) : HasSierpinskiDecomposition p ↔ BoundedNormalForm p :=
  (hasSierpinskiDecomposition_iff_normalForm hp hp5).trans normalForm_iff_boundedNormalForm

#print axioms secondBranch_lowerBound
#print axioms normalForm_iff_boundedNormalForm
#print axioms hasSierpinskiDecomposition_iff_boundedNormalForm

end SierpinskiBoundedNormalForm
