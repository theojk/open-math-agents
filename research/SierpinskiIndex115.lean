import SierpinskiSemiprimeRow

/-! Indices of `1 + 278460 * t` modulo 115: every prime in the progression has a
normal form, unless `23 ∣ t` or `t % 115 ∈ {20, 87, 112}`.
-/

namespace SierpinskiIndex115

open SierpinskiSemiprimeIndexCover (Row)
open SierpinskiFiveCofactor (NormalForm)

-- The rows encode the period, residue, type-I flag, and coefficients of r, s, k, h, w.
set_option maxRecDepth 4096

private def rows : List Row := [
  ⟨23, 2, false, [1], [23], [24], [1], [4843, 55692]⟩,
  ⟨23, 3, false, [2], [12107, 92820], [12109, 92820], [1], [7]⟩,
  ⟨23, 4, true, [23], [523021, 3007368], [54], [9686, 55692], [1]⟩,
  ⟨23, 5, true, [1], [351102, 1615068], [29], [12107, 55692], [23]⟩,
  ⟨23, 6, true, [23], [203397, 779688], [14], [14530, 55692], [1]⟩,
  ⟨23, 7, true, [1], [67799, 222768], [4], [16950, 55692], [23]⟩,
  ⟨23, 8, false, [58], [7687, 22100], [1549, 4420], [5], [1]⟩,
  ⟨23, 9, true, [23], [1067834, 2728908], [49], [21793, 55692], [1]⟩,
  ⟨23, 10, true, [23], [7118893, 16373448], [294], [24214, 55692], [1]⟩,
  ⟨23, 11, false, [5], [122607, 256360], [2114, 4420], [58], [1]⟩,
  ⟨23, 12, false, [10], [33527, 64260], [11179, 21420], [3], [2]⟩,
  ⟨23, 13, false, [1], [104927, 185640], [52464, 92820], [2], [7]⟩,
  ⟨23, 14, true, [23], [1519827, 2496858], [269], [5650, 9282], [6]⟩,
  ⟨23, 15, false, [14], [60535, 92820], [60549, 92820], [1], [1]⟩,
  ⟨23, 16, false, [7], [129141, 185640], [64574, 92820], [2], [1]⟩,
  ⟨23, 17, true, [23], [404776, 547638], [59], [6861, 9282], [6]⟩,
  ⟨23, 19, true, [23], [414058, 501228], [9], [46009, 55692], [1]⟩,
  ⟨23, 21, false, [2], [593241, 649740], [84749, 92820], [7], [1]⟩,
  ⟨23, 22, false, [3], [204887, 214200], [20489, 21420], [10], [2]⟩,
  ⟨115, 18, false, [10], [100247, 640458], [69], [1453, 9282], [1]⟩,
  ⟨115, 41, true, [5], [4110070, 11528244], [9], [456675, 1280916], [1]⟩,
  ⟨115, 43, true, [68422, 182988], [11873478893, 63509117412, 84924730800], [339244209, 1814551440, 2426420880], [35], [1]⟩,
  ⟨115, 64, true, [5], [9980007, 17932824], [14], [712858, 1280916], [1]⟩,
  ⟨115, 66, true, [5], [6616210, 11528244], [9], [735135, 1280916], [1]⟩,
  ⟨115, 89, true, [5], [13878447, 17932824], [14], [991318, 1280916], [1]⟩,
  ⟨115, 110, true, [1225282, 1280916], [25901396863, 54156183484, 28308243600], [5180524429, 10831492880, 5661648720], [5], [1]⟩]

/-- Every row has period dividing 115 and a valid polynomial certificate. -/
private theorem rows_valid : ∀ row ∈ rows, row.period ∣ 115 ∧ row.Valid 278460 := by
  decide

/-- Every residue modulo 115 is divisible by 23, composite (`t ≡ 1 mod 23`),
one of the three allowed residues, or hit by a row. -/
private theorem table : ∀ j < 115,
    j % 23 = 0 ∨ j % 23 = 1 ∨ j ∈ ([20, 87, 112] : List ℕ) ∨
      ∃ row ∈ rows, j % row.period = row.residue := by
  decide

theorem normalForm_or_index115 {t : ℕ} (hp : (1 + 278460 * t).Prime) :
    NormalForm (1 + 278460 * t) ∨ 23 ∣ t ∨ t % 115 ∈ ([20, 87, 112] : List ℕ) := by
  rcases table (t % 115) (Nat.mod_lt _ (by norm_num)) with h | h | h | ⟨row, hmem, hhit⟩
  · exact Or.inr (Or.inl (Nat.dvd_of_mod_eq_zero (by omega)))
  · -- 278460 ≡ -1 (mod 23), so 23 divides the prime 1 + 278460 * t > 23.
    exfalso
    have hd : 23 ∣ 1 + 278460 * t := Nat.dvd_of_mod_eq_zero (by omega)
    rcases (Nat.dvd_prime hp).mp hd with h1 | h1 <;> omega
  · exact Or.inr (Or.inr h)
  · left
    obtain ⟨hper, hvalid⟩ := rows_valid row hmem
    rw [Nat.mod_mod_of_dvd t hper] at hhit
    have hindex := Nat.mod_add_div t row.period
    rw [hhit] at hindex
    rw [← hindex]
    exact Row.sound hvalid (t / row.period)

#print axioms normalForm_or_index115

end SierpinskiIndex115
