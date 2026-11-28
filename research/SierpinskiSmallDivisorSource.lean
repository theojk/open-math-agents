import SierpinskiSmallOffsets
import Mathlib.Tactic.Ring.Basic

/-! When the divisor in the variable Type II test also divides a small shift of p,
the two ratio parameters are forced onto a single line. -/

namespace SierpinskiSmallDivisorSource

private theorem equal_of_small_difference {N a r h d : ℕ} (ha : a ≤ 4)
    (hr : 0 < r) (hh : 0 < h) (hn : d ∣ N + r) (hdA : d ∣ N + h * a)
    (hm : 5 * r * h ∣ d + 1) : r = h * a := by
  have hbound := Nat.le_of_dvd (show 0 < d + 1 by omega) hm
  have h1 : 5 * h ≤ 5 * r * h :=
    Nat.mul_le_mul_right h (show 5 ≤ 5 * r by omega)
  have h2 : 5 * r ≤ 5 * r * h := by simpa using Nat.mul_le_mul_left (5 * r) hh
  have h3 := Nat.mul_le_mul_left h ha
  rcases lt_trichotomy r (h * a) with hlt | heq | hgt
  · have hz : d ∣ h * a - r := by
      simpa only [Nat.add_sub_add_left] using Nat.dvd_sub hdA hn
    have := Nat.le_of_dvd (show 0 < h * a - r by omega) hz
    omega
  · exact heq
  · have hz : d ∣ r - h * a := by
      simpa only [Nat.add_sub_add_left] using Nat.dvd_sub hn hdA
    have := Nat.le_of_dvd (show 0 < r - h * a by omega) hz
    omega

/-- A divisor of p+a in the test forces r=ah for shifts up to four. -/
theorem ratio_forced {p a r h d : ℕ} (ha : a ≤ 4) (hr : 0 < r) (hh : 0 < h)
    (hs : d ∣ p + a) (hn : d ∣ h * p + r) (hm : 5 * r * h ∣ d + 1) :
    r = h * a := by
  apply equal_of_small_difference ha hr hh hn _ hm
  rw [← Nat.mul_add]
  exact Nat.dvd_mul_left_of_dvd hs h

/-- A divisor of ap+1 in the same test forces the opposite ratio. -/
theorem ratio_forced_linear {p a r h d : ℕ} (ha : a ≤ 4) (hr : 0 < r) (hh : 0 < h)
    (hs : d ∣ a * p + 1) (hn : d ∣ h * p + r) (hm : 5 * r * h ∣ d + 1) :
    h = r * a := by
  apply equal_of_small_difference (d := d) (N := h * a * p) ha hh hr
  · rw [show h * a * p + h = h * (a * p + 1) by ring1]
    exact Nat.dvd_mul_left_of_dvd hs h
  · rw [show h * a * p + r * a = a * (h * p + r) by ring1]
    exact Nat.dvd_mul_left_of_dvd hn a
  · simpa only [Nat.mul_right_comm 5 h r] using hm

/-- Searching across all positive r,h gives exactly the small-shift test. -/
theorem small_source_iff {p a : ℕ} (ha : 0 < a) (ha4 : a ≤ 4) :
    (∃ r h d : ℕ, 0 < r ∧ 0 < h ∧ 0 < d ∧ d ∣ p + a ∧
      d ∣ h * p + r ∧ 5 * r * h ∣ d + 1) ↔
    (∃ d : ℕ, 0 < d ∧ d ∣ p + a ∧ 5 * a ∣ d + 1) := by
  constructor
  · rintro ⟨r, h, d, hr, hh, hd, hs, hn, hm⟩
    have hdiag := ratio_forced ha4 hr hh hs hn hm
    refine ⟨d, hd, hs, Nat.dvd_trans ?_ hm⟩
    exact ⟨h * h, by rw [hdiag]; ring1⟩
  · rintro ⟨d, hd, hs, hm⟩
    exact ⟨a, 1, d, ha, by decide, hd, hs, by simpa using hs, by simpa using hm⟩

/-- Searching across all parameters for a divisor of ap+1 also reduces to one test. -/
theorem small_linear_source_iff {p a : ℕ} (ha : 0 < a) (ha4 : a ≤ 4) :
    (∃ r h d : ℕ, 0 < r ∧ 0 < h ∧ 0 < d ∧ d ∣ a * p + 1 ∧
      d ∣ h * p + r ∧ 5 * r * h ∣ d + 1) ↔
    (∃ d : ℕ, 0 < d ∧ d ∣ a * p + 1 ∧ 5 * a ∣ d + 1) := by
  constructor
  · rintro ⟨r, h, d, hr, hh, hd, hs, hn, hm⟩
    have hdiag := ratio_forced_linear ha4 hr hh hs hn hm
    refine ⟨d, hd, hs, Nat.dvd_trans ?_ hm⟩
    exact ⟨r * r, by rw [hdiag]; ring1⟩
  · rintro ⟨d, hd, hs, hm⟩
    exact ⟨1, a, d, by decide, ha, hd, hs, hs, by simpa using hm⟩

/-- For a parent H2 input no divisor of p+4 witnesses the variable test,
regardless of the two positive parameters. -/
theorem h2_excludes_source_four {p : ℕ} (hp : p % 180 = 1)
    (hH2 : ∀ v : ℕ, v ∣ (p + 4) / 5 → v % 4 ≠ 3) :
    ¬ ∃ r h d : ℕ, 0 < r ∧ 0 < h ∧ 0 < d ∧ d ∣ p + 4 ∧
      d ∣ h * p + r ∧ 5 * r * h ∣ d + 1 := by
  intro hex
  exact SierpinskiSmallOffsets.add_four_excluded p hp hH2
    ((small_source_iff (a := 4) (by decide) (by decide)).mp hex)

/-- The corresponding divisor restriction on (4p+1)/5 excludes the opposite source. -/
theorem excludes_linear_source_four {p : ℕ} (hp : p % 180 = 1)
    (hQ : ∀ v : ℕ, v ∣ (4 * p + 1) / 5 → v % 4 ≠ 3) :
    ¬ ∃ r h d : ℕ, 0 < r ∧ 0 < h ∧ 0 < d ∧ d ∣ 4 * p + 1 ∧
      d ∣ h * p + r ∧ 5 * r * h ∣ d + 1 := by
  intro hex
  have hshift : 4 * p - 3 + 4 = 4 * p + 1 := by omega
  apply SierpinskiSmallOffsets.add_four_excluded (4 * p - 3) (by omega) (hshift ▸ hQ)
  rw [hshift]
  exact (small_linear_source_iff (a := 4) (by decide) (by decide)).mp hex

#print axioms small_linear_source_iff
#print axioms excludes_linear_source_four
#print axioms small_source_iff
#print axioms h2_excludes_source_four

end SierpinskiSmallDivisorSource
