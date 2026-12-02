import SierpinskiSemiprimeRow

/-! Five positive rows governing the index modulo seven. -/

namespace SierpinskiOddSeven

open SierpinskiFiveCofactor (NormalForm)
open SierpinskiSemiprimeIndexCover (Row)

private def row7a : Row :=
  ⟨7, 4, true, [49], [313694, 548964], [69], [4547, 7956], [1]⟩

private def row7b : Row :=
  ⟨7, 5, true, [139235, 194922], [3956265913, 11077341678, 7753997160],
    [1978202574, 5538768300, 3876998580], [2], [1]⟩

private def row14 : Row :=
  ⟨14, 1, false, [7], [1137, 15912], [104], [11, 153], [7]⟩

private def row805 : Row :=
  ⟨805, 317, true, [3530963, 8966412], [138280627282, 702299574288, 891709673400],
    [27656831649, 140461708140, 178341934680], [5], [1]⟩

private def row7c : Row :=
  ⟨7, 3, false, [2], [83543, 194922], [49], [1705, 3978], [1]⟩

private def rows : List Row := [row7a, row7b, row14, row805, row7c]

/-- Each row is valid for `B = 278460`. -/
private theorem rows_valid : ∀ row ∈ rows, row.Valid 278460 := by
  decide +kernel

/-- The three period-seven rows cover the residues `3, 4, 5` modulo `7`. -/
theorem normalForm_of_mod7 {t : ℕ} (h : t % 7 ∈ ([3, 4, 5] : List ℕ)) :
    NormalForm (1 + 278460 * t) := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
  rcases h with h | h | h
  · exact Row.sound_of_mod (rows_valid row7c (by simp [rows])) h
  · exact Row.sound_of_mod (rows_valid row7a (by simp [rows])) h
  · exact Row.sound_of_mod (rows_valid row7b (by simp [rows])) h

/- Finite table modulo `1610 = 2 * 5 * 7 * 23`; every row period divides `1610`. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem table : ∀ a : ℕ, a < 1610 → a % 115 = 87 → a % 2 = 1 →
    a % 7 = 0 ∨ a % 7 = 6 ∨ a % 7 = 3 ∨ a % 7 = 4 ∨ a % 7 = 5 ∨
      a % 14 = 1 ∨ a % 805 = 317 := by
  decide +kernel

theorem normalForm_or_index7 {t : ℕ} (h115 : t % 115 = 87) (ho : t % 2 = 1) :
    NormalForm (1 + 278460 * t) ∨ t % 7 ∈ ([0, 6] : List ℕ) := by
  have h7 : t % 1610 % 7 = t % 7 := Nat.mod_mod_of_dvd t (by decide : (7 : ℕ) ∣ 1610)
  have hA115 : t % 1610 % 115 = 87 :=
    (Nat.mod_mod_of_dvd t (by decide : (115 : ℕ) ∣ 1610)).trans h115
  have hA2 : t % 1610 % 2 = 1 :=
    (Nat.mod_mod_of_dvd t (by decide : (2 : ℕ) ∣ 1610)).trans ho
  have hlt : t % 1610 < 1610 := Nat.mod_lt t (by decide)
  rcases table (t % 1610) hlt hA115 hA2 with h1 | h1 | h1 | h1 | h1 | h1 | h1
  · right
    rw [← h7, h1]
    decide
  · right
    rw [← h7, h1]
    decide
  · left
    apply normalForm_of_mod7
    rw [← h7, h1]
    decide
  · left
    apply normalForm_of_mod7
    rw [← h7, h1]
    decide
  · left
    apply normalForm_of_mod7
    rw [← h7, h1]
    decide
  · left
    apply Row.sound_of_mod (rows_valid row14 (by simp [rows]))
    change t % 14 = 1
    rw [← Nat.mod_mod_of_dvd t (by decide : (14 : ℕ) ∣ 1610)]
    exact h1
  · left
    apply Row.sound_of_mod (rows_valid row805 (by simp [rows]))
    change t % 805 = 317
    rw [← Nat.mod_mod_of_dvd t (by decide : (805 : ℕ) ∣ 1610)]
    exact h1

end SierpinskiOddSeven

#print axioms SierpinskiOddSeven.normalForm_of_mod7
#print axioms SierpinskiOddSeven.normalForm_or_index7
