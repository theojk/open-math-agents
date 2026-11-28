import Lean.Elab.Tactic.Omega

/-! Exact witness criteria at offsets four and nine. The divisor split and
numerator cancellation follow the offset-fourteen proof in commit `eedc914`. -/

namespace SierpinskiFourNine

/-- At offset four, a witness exists exactly when a positive divisor is
congruent to three modulo four. -/
theorem fixedFour_iff {n : Nat} (hnmod : n % 4 = 1) :
    (∃ r s : Nat, 0 < r ∧ 0 < s ∧ r * s ∣ n ∧ 4 ∣ r + s) ↔
      ∃ d : Nat, 0 < d ∧ d ∣ n ∧ d % 4 ≠ 1 := by
  constructor
  · rintro ⟨r, s, hr, hs, hrs, hsum⟩
    by_cases hex : ∃ d : Nat, 0 < d ∧ d ∣ n ∧ d % 4 ≠ 1
    · exact hex
    · have neutral {d : Nat} (hpos : 0 < d) (hd : d ∣ n) : d % 4 = 1 := by
        by_cases hmod : d % 4 = 1
        · exact hmod
        · exact (hex ⟨d, hpos, hd, hmod⟩).elim
      have hrmod := neutral hr (Nat.dvd_trans (Nat.dvd_mul_right r s) hrs)
      have hsmod := neutral hs (Nat.dvd_trans (Nat.dvd_mul_left s r) hrs)
      omega
  · rintro ⟨d, hdpos, hd, hdmod⟩
    have hdodd : d % 2 = 1 := by
      by_cases heven : 2 ∣ d
      · have hneven := Nat.dvd_trans heven hd
        omega
      · omega
    exact ⟨1, d, by decide, hdpos, by simpa using hd, by omega⟩

/-- At offset nine, witnesses divide twice the quotient, and the divisor
criterion applies to the quotient itself. -/
theorem fixedNine_iff {n : Nat} (hnmod : n % 9 = 1) :
    (∃ r s : Nat, 0 < r ∧ 0 < s ∧ r * s ∣ 2 * n ∧ 9 ∣ r + s) ↔
      ∃ d : Nat, 0 < d ∧ d ∣ n ∧ d % 9 ≠ 1 := by
  constructor
  · rintro ⟨r, s, hr, hs, hrs, hsum⟩
    by_cases hex : ∃ d : Nat, 0 < d ∧ d ∣ n ∧ d % 9 ≠ 1
    · exact hex
    · have residue {t : Nat} (ht : 0 < t) (hd : t ∣ 2 * n) :
          t % 9 = 1 ∨ t % 9 = 2 := by
        obtain ⟨a, b, ha, hb, hab⟩ := Nat.dvd_mul.mp hd
        have hbpos : 0 < b := by
          cases b with
          | zero => simp [← hab] at ht
          | succ b => omega
        have hbmod : b % 9 = 1 := by
          by_cases hmod : b % 9 = 1
          · exact hmod
          · exact (hex ⟨b, hbpos, hb, hmod⟩).elim
        have hale := Nat.le_of_dvd (by decide : 0 < (2 : Nat)) ha
        have hapos := Nat.pos_of_dvd_of_pos ha (by decide : 0 < (2 : Nat))
        have ha_cases : a = 1 ∨ a = 2 := by omega
        rw [← hab, Nat.mul_mod, hbmod]
        rcases ha_cases with rfl | rfl <;> decide
      have hrmod := residue hr (Nat.dvd_trans (Nat.dvd_mul_right r s) hrs)
      have hsmod := residue hs (Nat.dvd_trans (Nat.dvd_mul_left s r) hrs)
      omega
  · rintro ⟨g, hg, ⟨h, hn⟩, hgmod⟩
    have hh : 0 < h := by
      cases h with
      | zero => simp [hn] at hnmod
      | succ h => omega
    have hinv : ((g % 9) * (h % 9)) % 9 = 1 := by
      rw [← Nat.mul_mod, ← hn, hnmod]
    have hg_cases : g % 9 = 2 ∨ g % 9 = 4 ∨ g % 9 = 5 ∨
        g % 9 = 7 ∨ g % 9 = 8 := by
      by_cases hnonunit : g % 9 = 0 ∨ g % 9 = 3 ∨ g % 9 = 6
      · rcases hnonunit with hz | hz | hz <;> rw [hz] at hinv <;> omega
      · omega
    rcases hg_cases with hg2 | hg4 | hg5 | hg7 | hg8
    · rw [hg2] at hinv
      have hh5 : h % 9 = 5 := by omega
      exact ⟨2 * g, h, by omega, hh, ⟨1, by simp [hn, Nat.mul_assoc]⟩, by omega⟩
    · exact ⟨1, 2 * g, by decide, by omega, ⟨h, by simp [hn, Nat.mul_assoc]⟩, by omega⟩
    · rw [hg5] at hinv
      have hh2 : h % 9 = 2 := by omega
      exact ⟨2 * h, g, by omega, hg,
        ⟨1, by simp [hn, Nat.mul_assoc, Nat.mul_comm g h]⟩, by omega⟩
    · rw [hg7] at hinv
      have hh4 : h % 9 = 4 := by omega
      exact ⟨1, 2 * h, by decide, by omega,
        ⟨g, by simp [hn, Nat.mul_assoc, Nat.mul_comm g h]⟩, by omega⟩
    · exact ⟨1, g, by decide, hg, ⟨2 * h, by simp [hn, Nat.mul_left_comm]⟩, by omega⟩

private theorem scaled_product_dvd {a q : Nat} (ha : 5 * q = a) (r s : Nat) :
    (5 * r * s ∣ a) ↔ (r * s ∣ q) := by
  rw [Nat.mul_assoc, ← ha]
  exact Nat.mul_dvd_mul_iff_left (by decide : 0 < (5 : Nat))

private theorem four_numerator_iff {a : Nat} (ha : a % 20 = 5) :
    (∃ r s : Nat, 0 < r ∧ 0 < s ∧ 5 * r * s ∣ a ∧ 4 ∣ r + s) ↔
      ∃ d : Nat, 0 < d ∧ d ∣ a / 5 ∧ d % 4 ≠ 1 := by
  simpa only [scaled_product_dvd (q := a / 5) (by omega : 5 * (a / 5) = a)] using
    (fixedFour_iff (n := a / 5) (by omega))

private theorem nine_numerator_iff {a : Nat} (ha : a % 90 = 10) :
    (∃ r s : Nat, 0 < r ∧ 0 < s ∧ 5 * r * s ∣ a ∧ 9 ∣ r + s) ↔
      ∃ d : Nat, 0 < d ∧ d ∣ a / 10 ∧ d % 9 ≠ 1 := by
  simpa only [scaled_product_dvd (q := 2 * (a / 10))
    (by omega : 5 * (2 * (a / 10)) = a)] using
    (fixedNine_iff (n := a / 10) (by omega))

/-- The Type II offset-four criterion on the residual class. -/
theorem typeII_four_iff {p : Nat} (hpmod : p % 278460 = 1) :
    (∃ r s : Nat, 0 < r ∧ 0 < s ∧ 5 * r * s ∣ p + 4 ∧ 4 ∣ r + s) ↔
      ∃ d : Nat, 0 < d ∧ d ∣ (p + 4) / 5 ∧ d % 4 ≠ 1 :=
  four_numerator_iff (by omega)

/-- The Type I offset-four criterion on the residual class. -/
theorem typeI_four_iff {p : Nat} (hpmod : p % 278460 = 1) :
    (∃ r s : Nat, 0 < r ∧ 0 < s ∧ 5 * r * s ∣ 4 * p + 1 ∧ 4 ∣ r + s) ↔
      ∃ d : Nat, 0 < d ∧ d ∣ (4 * p + 1) / 5 ∧ d % 4 ≠ 1 :=
  four_numerator_iff (by omega)

/-- The Type II offset-nine criterion on the residual class. -/
theorem typeII_nine_iff {p : Nat} (hpmod : p % 278460 = 1) :
    (∃ r s : Nat, 0 < r ∧ 0 < s ∧ 5 * r * s ∣ p + 9 ∧ 9 ∣ r + s) ↔
      ∃ d : Nat, 0 < d ∧ d ∣ (p + 9) / 10 ∧ d % 9 ≠ 1 :=
  nine_numerator_iff (by omega)

/-- The Type I offset-nine criterion on the residual class. -/
theorem typeI_nine_iff {p : Nat} (hpmod : p % 278460 = 1) :
    (∃ r s : Nat, 0 < r ∧ 0 < s ∧ 5 * r * s ∣ 9 * p + 1 ∧ 9 ∣ r + s) ↔
      ∃ d : Nat, 0 < d ∧ d ∣ (9 * p + 1) / 10 ∧ d % 9 ≠ 1 :=
  nine_numerator_iff (by omega)

#print axioms fixedFour_iff
#print axioms fixedNine_iff
#print axioms typeII_four_iff
#print axioms typeI_four_iff
#print axioms typeII_nine_iff
#print axioms typeI_nine_iff

end SierpinskiFourNine
