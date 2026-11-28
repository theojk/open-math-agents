import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Ring.Basic

namespace SierpinskiFourteen

/-- The fixed-offset criterion proposed by agy, with the factor of three
coming from the numerator divided by fifteen. -/
theorem fixedFourteen_iff {n : ℕ} (hnmod : n % 14 = 1) :
    (∃ r s : ℕ, 0 < r ∧ 0 < s ∧ r * s ∣ 3 * n ∧ 14 ∣ r + s) ↔
      ∃ d : ℕ, 0 < d ∧ d ∣ n ∧ d % 7 ≠ 1 := by
  constructor
  · rintro ⟨r, s, hr, hs, hrs, hsum⟩
    by_contra! hall
    have residue {t : ℕ} (ht : 0 < t) (hd : t ∣ 3 * n) :
        t % 7 = 1 ∨ t % 7 = 3 := by
      obtain ⟨a, b, ha, hb, hab⟩ := Nat.dvd_mul.mp hd
      have hbpos : 0 < b := by
        cases b with
        | zero => simp [← hab] at ht
        | succ b => omega
      have hbmod := hall b hbpos hb
      have ha_le := Nat.le_of_dvd (by decide : 0 < (3 : ℕ)) ha
      have ha_cases : a = 1 ∨ a = 3 := by
        have hne : a ≠ 2 := by
          intro h
          subst a
          omega
        have hpos := Nat.pos_of_dvd_of_pos ha (by decide : 0 < (3 : ℕ))
        omega
      rw [← hab, Nat.mul_mod, hbmod]
      rcases ha_cases with rfl | rfl <;> decide
    have hrmod := residue hr (Nat.dvd_trans (Nat.dvd_mul_right r s) hrs)
    have hsmod := residue hs (Nat.dvd_trans (Nat.dvd_mul_left s r) hrs)
    omega
  · rintro ⟨g, hg, ⟨h, hn⟩, hgmod⟩
    have hpos : 0 < h := by
      have hnpos : 0 < n := by omega
      cases h with
      | zero => simp [hn] at hnpos
      | succ h => omega
    have hodd : n % 2 = 1 := by omega
    rw [hn, Nat.mul_mod] at hodd
    have hgodd : g % 2 = 1 := by
      by_contra hg_even
      have : g % 2 = 0 := by omega
      simp [this] at hodd
    have hhodd : h % 2 = 1 := by
      by_contra hh_even
      have : h % 2 = 0 := by omega
      simp [this] at hodd
    have hinv : (g % 7 * (h % 7)) % 7 = 1 := by
      rw [← Nat.mul_mod, ← hn]
      omega
    have hgne : g % 7 ≠ 0 := by
      intro hz
      simp [hz] at hinv
    have hcases : g % 7 = 2 ∨ g % 7 = 3 ∨ g % 7 = 4 ∨
        g % 7 = 5 ∨ g % 7 = 6 := by omega
    rcases hcases with hg2 | hg3 | hg4 | hg5 | hg6
    · exact ⟨1, 3 * g, by decide, by omega, ⟨h, by simp [hn, Nat.mul_assoc]⟩,
        by omega⟩
    · rw [hg3] at hinv
      have hh5 : h % 7 = 5 := by omega
      exact ⟨3 * g, h, by omega, hpos, ⟨1, by simp [hn, Nat.mul_assoc]⟩, by omega⟩
    · exact ⟨3, g, by decide, hg, ⟨h, by simp [hn, Nat.mul_assoc]⟩, by omega⟩
    · rw [hg5] at hinv
      have hh3 : h % 7 = 3 := by omega
      exact ⟨3 * h, g, by omega, hg, ⟨1, by rw [hn]; ring1⟩, by omega⟩
    · exact ⟨1, g, by decide, hg, ⟨3 * h, by rw [hn]; ring1⟩, by omega⟩

private theorem normalize_numerator {a : ℕ} (hamod : a % 210 = 15) :
    0 < a ∧ 0 < a / 15 ∧ 15 * (a / 15) = a ∧
      3 * (a / 15) = a / 5 ∧ (a / 15) % 14 = 1 := by
  omega

/-- Exact quotient normalization for the Type II numerator. -/
theorem typeII_normalization {p : ℕ} (hpmod : p % 278460 = 1) :
    let a := p + 14
    0 < a ∧ 0 < a / 15 ∧ 15 * (a / 15) = a ∧
      3 * (a / 15) = a / 5 ∧ (a / 15) % 14 = 1 :=
  normalize_numerator (by omega)

/-- Exact quotient normalization for the Type I numerator. -/
theorem typeI_normalization {p : ℕ} (hpmod : p % 278460 = 1) :
    let a := 14 * p + 1
    0 < a ∧ 0 < a / 15 ∧ 15 * (a / 15) = a ∧
      3 * (a / 15) = a / 5 ∧ (a / 15) % 14 = 1 :=
  normalize_numerator (by omega)

private theorem numerator_iff {a : ℕ}
    (ha : 15 * (a / 15) = a) (hnmod : (a / 15) % 14 = 1) :
    (∃ r s : ℕ, 0 < r ∧ 0 < s ∧ 5 * r * s ∣ a ∧ 14 ∣ r + s) ↔
      ∃ d : ℕ, 0 < d ∧ d ∣ a / 15 ∧ d % 7 ≠ 1 := by
  have hdiv (r s : ℕ) : (5 * r * s ∣ a) ↔ (r * s ∣ 3 * (a / 15)) := by
    have hscaled : 5 * (3 * (a / 15)) = a := by
      rw [← Nat.mul_assoc, ha]
    conv_lhs => rw [Nat.mul_assoc, ← hscaled]
    exact Nat.mul_dvd_mul_iff_left (by decide : 0 < (5 : ℕ))
  simpa only [hdiv] using (fixedFourteen_iff hnmod)

/-- The exact fixed-offset Type II criterion on the residual class. -/
theorem typeII_iff {p : ℕ} (hpmod : p % 278460 = 1) :
    (∃ r s : ℕ, 0 < r ∧ 0 < s ∧ 5 * r * s ∣ p + 14 ∧ 14 ∣ r + s) ↔
      ∃ d : ℕ, 0 < d ∧ d ∣ (p + 14) / 15 ∧ d % 7 ≠ 1 := by
  obtain ⟨_, _, ha, _, hnmod⟩ := typeII_normalization hpmod
  exact numerator_iff ha hnmod

/-- The exact fixed-offset Type I criterion on the residual class. -/
theorem typeI_iff {p : ℕ} (hpmod : p % 278460 = 1) :
    (∃ r s : ℕ, 0 < r ∧ 0 < s ∧ 5 * r * s ∣ 14 * p + 1 ∧ 14 ∣ r + s) ↔
      ∃ d : ℕ, 0 < d ∧ d ∣ (14 * p + 1) / 15 ∧ d % 7 ≠ 1 := by
  obtain ⟨_, _, ha, _, hnmod⟩ := typeI_normalization hpmod
  exact numerator_iff ha hnmod

#print axioms fixedFourteen_iff
#print axioms typeII_normalization
#print axioms typeI_normalization
#print axioms typeII_iff
#print axioms typeI_iff

end SierpinskiFourteen
