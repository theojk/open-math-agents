import SierpinskiFixedDenominator
import SierpinskiMidpointGap
import SierpinskiFiveCofactor
import SierpinskiPrimePivot

/-! A bounded search for a first denominator and a divisor of its square. -/

namespace SierpinskiGapSearch

open SierpinskiFiveCofactor (NormalForm)

/-- The interval and quantitative gap for a first denominator. -/
def MidpointBounds (p M : ℕ) : Prop :=
  let D := 2 * p - 5 * M
  p < 5 * M ∧ 5 * M < 2 * p ∧ 5 * p ≤ 9 * D ^ 2 + 9 * D + 1

/-- A certificate at the offset `k = 5 * M - p`. -/
def DivisorTargets (p M d : ℕ) : Prop :=
  let k := 5 * M - p
  d ∣ M ^ 2 ∧ (k ∣ M + d ∨ k ∣ 5 * d + 1)

/-- The midpoint bounds restrict `M`, and divisibility restricts `d` to
the positive divisors of `M ^ 2`. -/
def GapSearch (p : ℕ) : Prop :=
  ∃ M d : ℕ, MidpointBounds p M ∧ DivisorTargets p M d

private theorem midpointBounds_of_small {p M : ℕ} (hlo : p < 5 * M)
    (hsmall : 2 * (5 * M) ≤ 3 * p) : MidpointBounds p M := by
  let D := 2 * p - 5 * M
  have hhi : 5 * M < 2 * p := by omega
  have hD : 1 ≤ D := by dsimp [D]; omega
  have hpD : p ≤ 2 * D := by dsimp [D]; omega
  have hsq : D ≤ D ^ 2 := by
    simpa [pow_two] using Nat.mul_le_mul_left D hD
  refine ⟨hlo, hhi, ?_⟩
  change 5 * p ≤ 9 * D ^ 2 + 9 * D + 1
  omega

/-- In the midpoint interval the two fixed-denominator divisor targets
are equivalent to a positive pair of remaining denominators. -/
theorem fixed_denominator_iff_targets {p M : ℕ} (hp : p.Prime)
    (hlo : p < 5 * M) (hhi : 5 * M < 2 * p) :
    (∃ y z : ℕ, 0 < y ∧ 0 < z ∧ 5 * M * y * z = p * (M * y + M * z + y * z)) ↔
      ∃ d : ℕ, DivisorTargets p M d := by
  have hM : 0 < M := by omega
  have hpM : p.Coprime M := hp.coprime_iff_not_dvd.mpr fun hd =>
    (by omega : ¬ p ≤ M) (Nat.le_of_dvd hM hd)
  have hMp : (5 * M - p).Coprime M := by
    change (5 * M - p).gcd M = 1
    rw [Nat.gcd_sub_left_left_of_dvd M hlo.le (dvd_mul_left M 5)]
    exact hpM
  have hpp : (5 * M - p).Coprime p := by
    exact (hp.coprime_iff_not_dvd.mpr fun hd =>
      (by omega : ¬ p ≤ 5 * M - p) (Nat.le_of_dvd (by omega) hd)).symm
  exact SierpinskiFixedDenominator.fixed_denominator_iff_offsets hp (by omega) hM hpp hMp
    (by omega)

private theorem gapSearch_of_ordered {p r s j : ℕ} (hp : p.Prime) (hpgt : 5 < p)
    (hp5 : p % 5 = 1) (hr : 0 < r) (hs : 0 < s) (hj : 0 < j) (hrs : r ≤ s)
    (hsum : j ∣ r + s) (hprod : 5 * r * s ∣ p + j ∨ 5 * r * s ∣ p * j + 1) :
    GapSearch p := by
  obtain ⟨h, hsum⟩ := hsum
  have hh : 0 < h := Nat.pos_of_ne_zero (by rintro rfl; simp at hsum; omega)
  rcases hprod with ⟨w, hw⟩ | ⟨w, hw⟩
  · let M := w * r * s
    let d := w * s ^ 2
    have hwpos : 0 < w := Nat.pos_of_ne_zero (by rintro rfl; simp at hw; omega)
    have hM : 5 * M = p + j := by rw [hw]; dsimp [M]; ring
    have hjle : j ≤ r + s := Nat.le_of_dvd (by omega) ⟨h, hsum⟩
    have hrs' : r + s ≤ r * s + 1 := by
      obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ r by omega)
      obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ s by omega)
      nlinarith only [Nat.zero_le (a * b)]
    have hMle : r * s ≤ M := by
      simpa only [M, mul_assoc, one_mul] using
        Nat.mul_le_mul_right (r * s) (show 1 ≤ w by omega)
    have hsmall : 4 * M ≤ p + 1 := by omega
    refine ⟨M, d, midpointBounds_of_small (by omega) (by omega), ?_, Or.inl ?_⟩
    · exact ⟨w * r ^ 2, by dsimp [M, d]; ring⟩
    · rw [show 5 * M - p = j by omega, show M + d = w * s * (r + s) by
        dsimp [M, d]; ring]
      exact Nat.dvd_mul_left_of_dvd ⟨h, hsum⟩ (w * s)
  · let M := w * h * r
    have hwpos : 0 < w := Nat.pos_of_ne_zero (by rintro rfl; simp at hw)
    have heq : 5 * w * r * s = p * j + 1 := by rw [hw]; ring
    have hlo : p < 5 * M := by
      apply Nat.lt_of_mul_lt_mul_right (a := s)
      calc
        p * s < p * s + (p * r + h) := by omega
        _ = p * (r + s) + h := by ring
        _ = (p * j + 1) * h := by rw [hsum]; ring
        _ = (5 * M) * s := by rw [← heq]; dsimp [M]; ring
    obtain ⟨hhi, hgap⟩ :=
      SierpinskiMidpointGap.midpointGap_of_typeI hp5 hwpos hh hr hrs heq hsum
    obtain ⟨d, hd⟩ := (fixed_denominator_iff_targets hp hlo hhi).mp (by
      refine ⟨w * h * s, p * w * r * s, by positivity, by positivity, ?_⟩
      dsimp [M]
      calc
        _ = (p * w * w * h * h * r * s) * (5 * w * r * s) := by ring
        _ = (p * w * w * h * h * r * s) * (p * j + 1) := by rw [heq]
        _ = (p * w * w * h * r * s) * (p * (j * h) + h) := by ring
        _ = (p * w * w * h * r * s) * (p * (r + s) + h) := by rw [hsum]
        _ = _ := by ring)
    exact ⟨M, d, ⟨hlo, hhi, hgap⟩, hd⟩

/-- Every normal-form witness yields a divisor certificate in the midpoint range. -/
theorem gapSearch_of_normalForm {p : ℕ} (hp : p.Prime) (hpgt : 5 < p)
    (hp5 : p % 5 = 1) (hn : NormalForm p) : GapSearch p := by
  obtain ⟨r, s, j, hr, hs, hj, hsum, hprod⟩ := hn
  rcases le_total r s with hrs | hsr
  · exact gapSearch_of_ordered hp hpgt hp5 hr hs hj hrs hsum hprod
  · exact gapSearch_of_ordered hp hpgt hp5 hs hr hj hsr
      (by simpa only [add_comm s r] using hsum)
      (by simpa only [mul_right_comm 5 s r] using hprod)

/-- A successful search gives a positive solution of the cleared fraction equation. -/
theorem decomposition_of_gapSearch {p : ℕ} (hp : p.Prime) (h : GapSearch p) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 5 * x * y * z = p * (x * y + x * z + y * z) := by
  obtain ⟨M, d, ⟨hlo, hhi, _⟩, hd⟩ := h
  obtain ⟨y, z, hy, hz, he⟩ := (fixed_denominator_iff_targets hp hlo hhi).mpr ⟨d, hd⟩
  exact ⟨M, y, z, by omega, hy, hz, he⟩

/-- The two mod-five divisor conditions used here follow from twelve-quotient
neutrality. Under those conditions the pivot can be restricted to composites. -/
theorem gapSearch_iff_composite {p : ℕ} (hp : p.Prime)
    (hb : p % 278460 = 1)
    (hlinear : ∀ t : ℕ, 0 < t → t ∣ (p + 5) / 6 → t % 5 = 1)
    (hquadratic : ∀ t : ℕ, 0 < t → t ∣ (p ^ 2 + 5) / 6 → t % 5 = 1) :
    GapSearch p ↔ ∃ M d : ℕ, 1 < M ∧ ¬ M.Prime ∧ MidpointBounds p M ∧ DivisorTargets p M d := by
  constructor
  · rintro ⟨M, d, hbnds, hd⟩
    have ⟨hlo, hhi, _⟩ := hbnds
    by_cases hM : M.Prime
    · obtain ⟨N, e, hN, hNc, hl, hu, he, hs⟩ :=
        SierpinskiPrimePivot.small_composite_pivot_of_prime hb hlinear hquadratic
          hp hM hlo (by omega) hd.1 hd.2
      exact ⟨N, e, hN, hNc, midpointBounds_of_small hl (by omega), he, Or.inl hs⟩
    · exact ⟨M, d, by omega, hM, hbnds, hd⟩
  · rintro ⟨M, d, _, _, hbnds, hd⟩
    exact ⟨M, d, hbnds, hd⟩

#print axioms gapSearch_of_normalForm
#print axioms decomposition_of_gapSearch
#print axioms gapSearch_iff_composite

end SierpinskiGapSearch
