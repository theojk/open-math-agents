import SierpinskiFourNine
import SierpinskiCenteredDivisor
import SierpinskiFixedDenominator

/-! The literal offsets four and nine on the original H2 progression `p % 180 = 1`.
The proof uses the fixed-offset witness criteria in `SierpinskiFourNine`, the
centered divisor normal form, and the prescribed-denominator splitting theorem. -/

namespace SierpinskiLeastLiteralNine

open SierpinskiFixedDenominator (HasDivisor fixed_denominator_iff)

/-- The cleared equation for `5/p = 1/x + 1/y + 1/z`, with first denominator `x`. -/
def LiteralSplit (p x : ℕ) : Prop :=
  ∃ y z : ℕ, 0 < y ∧ 0 < z ∧ 5 * x * y * z = p * (x * y + x * z + y * z)

/-- When `p ≡ 1 (mod k)`, the two centered divisor targets give the same test. -/
private theorem literalSplit_iff_witness {p k M : ℕ} (hp : p.Prime) (hk : 1 < k)
    (hM : 0 < M) (hcM : k.Coprime M) (hpmod : p % k = 1) (hpiv : 5 * M = p + k) :
    LiteralSplit p M ↔ ∃ r s : ℕ, 0 < r ∧ 0 < s ∧ r * s ∣ M ∧ k ∣ r + s := by
  have hkpos : 0 < k := by omega
  have hcp : k.Coprime p := by
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec k p, hpmod, Nat.gcd_one_left]
  have hpcongr : Nat.ModEq k p 1 := by
    change p % k = 1 % k
    rw [hpmod, Nat.mod_eq_of_lt hk]
  have htargets : HasDivisor k (M ^ 2) (p * M) ↔ HasDivisor k (M ^ 2) M := by
    unfold HasDivisor
    refine exists_congr fun d => and_congr_right fun _ => ?_
    have hshift : Nat.ModEq k (p * M + d) (M + d) := by
      simpa only [Nat.one_mul] using (hpcongr.mul_right M).add (Nat.ModEq.refl d)
    exact hshift.dvd_iff (dvd_refl k)
  calc
    LiteralSplit p M ↔ HasDivisor k (M ^ 2) M ∨ HasDivisor k (M ^ 2) (p * M) :=
      fixed_denominator_iff hp hkpos hM hcp hcM hpiv
    _ ↔ HasDivisor k (M ^ 2) M := by rw [htargets, or_self]
    _ ↔ (∃ r s : ℕ, 0 < r ∧ 0 < s ∧ 0 < k ∧ k ∣ r + s ∧ 5 * r * s ∣ p + k) := by
      simpa only [HasDivisor, Nat.add_comm] using
        (SierpinskiCenteredDivisor.normalFormWitness_iff hM hcM hpiv).symm
    _ ↔ _ := by
      have hcancel (r s : ℕ) : (5 * r * s ∣ p + k) ↔ r * s ∣ M := by
        rw [← hpiv, Nat.mul_assoc]
        exact Nat.mul_dvd_mul_iff_left (by decide)
      constructor
      · rintro ⟨r, s, hr, hs, _, hsum, hd⟩
        exact ⟨r, s, hr, hs, (hcancel r s).mp hd, hsum⟩
      · rintro ⟨r, s, hr, hs, hd, hsum⟩
        exact ⟨r, s, hr, hs, hkpos, hsum, (hcancel r s).mpr hd⟩

/-- Offset four works exactly when the head quotient has a divisor `3 mod 4`. -/
theorem literalSplit_four_iff {p : ℕ} (hp : p.Prime) (hpmod : p % 180 = 1) :
    LiteralSplit p ((p + 4) / 5) ↔
      ∃ d : ℕ, 0 < d ∧ d ∣ (p + 4) / 5 ∧ d % 4 = 3 := by
  have hMmod : ((p + 4) / 5) % 4 = 1 := by omega
  have hcM : Nat.Coprime 4 ((p + 4) / 5) := by
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec 4, hMmod, Nat.gcd_one_left]
  rw [literalSplit_iff_witness (k := 4) hp (by decide) (by omega) hcM (by omega)
    (by omega), SierpinskiFourNine.fixedFour_iff hMmod]
  constructor
  · rintro ⟨d, hdpos, hd, hdmod⟩
    have hdodd : d % 2 = 1 := by
      by_contra h
      have hdeven : 2 ∣ d := by omega
      have hMeven := Nat.dvd_trans hdeven hd
      omega
    exact ⟨d, hdpos, hd, by omega⟩
  · rintro ⟨d, hdpos, hd, hdmod⟩
    exact ⟨d, hdpos, hd, by omega⟩

/-- The original H2 head condition excludes the literal offset-four split. -/
theorem no_literalSplit_four {p : ℕ} (hp : p.Prime) (hpmod : p % 180 = 1)
    (hhead : ∀ d : ℕ, 0 < d → d ∣ (p + 4) / 5 → d % 4 ≠ 3) :
    ¬ LiteralSplit p ((p + 4) / 5) := by
  intro hsplit
  obtain ⟨d, hdpos, hd, hdmod⟩ := (literalSplit_four_iff hp hpmod).mp hsplit
  exact hhead d hdpos hd hdmod

/-- Offset nine works exactly when the half-quotient has a divisor outside `1 mod 9`. -/
theorem literalSplit_nine_iff {p : ℕ} (hp : p.Prime) (hpmod : p % 180 = 1) :
    LiteralSplit p ((p + 9) / 5) ↔
      ∃ d : ℕ, 0 < d ∧ d ∣ (p + 9) / 10 ∧ d % 9 ≠ 1 := by
  have hMmod : ((p + 9) / 5) % 9 = 2 := by omega
  have hcM : Nat.Coprime 9 ((p + 9) / 5) := by
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec 9, hMmod]
    decide
  have hM : (p + 9) / 5 = 2 * ((p + 9) / 10) := by omega
  rw [literalSplit_iff_witness (k := 9) hp (by decide) (by omega) hcM (by omega)
    (by omega), hM]
  exact SierpinskiFourNine.fixedNine_iff (by omega)

/-- Positivity of the two remaining terms forces `5 * x > p`. -/
theorem five_mul_gt_of_literalSplit {p x : ℕ} (hp : 0 < p) (hsplit : LiteralSplit p x) :
    p < 5 * x := by
  obtain ⟨y, z, hy, hz, heq⟩ := hsplit
  have hx : 0 < x := by
    by_contra h
    have hxzero : x = 0 := by omega
    have hprod := Nat.mul_pos hp (Nat.mul_pos hy hz)
    simp only [hxzero, Nat.mul_zero, Nat.zero_mul, Nat.zero_add] at heq
    omega
  apply Nat.lt_of_mul_lt_mul_right (a := y * z)
  rw [← Nat.mul_assoc (5 * x) y z, heq]
  apply Nat.mul_lt_mul_of_pos_left _ hp
  have hxy := Nat.mul_pos hx hy
  omega

/-- With the H2 head condition, every literal first denominator is at least the offset-nine one. -/
theorem literalSplit_lower_bound {p x : ℕ} (hp : p.Prime) (hpmod : p % 180 = 1)
    (hhead : ∀ d : ℕ, 0 < d → d ∣ (p + 4) / 5 → d % 4 ≠ 3)
    (hsplit : LiteralSplit p x) :
    (p + 9) / 5 ≤ x := by
  have hgt := five_mul_gt_of_literalSplit hp.pos hsplit
  by_contra hlt
  have hx : x = (p + 4) / 5 := by omega
  exact no_literalSplit_four hp hpmod hhead (hx ▸ hsplit)

/-- The divisor test characterizes when the lower bound is attained. -/
theorem least_literal_nine_iff {p : ℕ} (hp : p.Prime) (hpmod : p % 180 = 1)
    (hhead : ∀ d : ℕ, 0 < d → d ∣ (p + 4) / 5 → d % 4 ≠ 3) :
    (LiteralSplit p ((p + 9) / 5) ∧ ∀ x : ℕ, LiteralSplit p x → (p + 9) / 5 ≤ x) ↔
      ∃ d : ℕ, 0 < d ∧ d ∣ (p + 9) / 10 ∧ d % 9 ≠ 1 := by
  constructor
  · intro hmin
    exact (literalSplit_nine_iff hp hpmod).mp hmin.1
  · intro hdiv
    exact ⟨(literalSplit_nine_iff hp hpmod).mpr hdiv,
      fun _ hsplit => literalSplit_lower_bound hp hpmod hhead hsplit⟩

#print axioms literalSplit_four_iff
#print axioms no_literalSplit_four
#print axioms literalSplit_nine_iff
#print axioms five_mul_gt_of_literalSplit
#print axioms literalSplit_lower_bound
#print axioms least_literal_nine_iff

end SierpinskiLeastLiteralNine
