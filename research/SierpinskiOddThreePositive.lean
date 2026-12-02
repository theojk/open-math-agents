import SierpinskiSemiprimeRow

/-! Three positive polynomial identities on index progressions. -/

namespace SierpinskiOddThreePositive

open SierpinskiFiveCofactor (NormalForm)
open SierpinskiSemiprimeIndexCover (Row)

private def row86 : Row :=
  ⟨86, 45, true, [58283, 111384], [5071714211, 19385105831, 18523437660], [5071772494, 19385217215, 18523437660], [1], [43]⟩

private def row92 : Row :=
  ⟨92, 87, true, [184], [250160, 264537], [19], [13176, 13923], [2]⟩

private def row304 : Row :=
  ⟨304, 133, false, [32], [115735, 264537], [19], [6093, 13923], [2]⟩

private def rows : List Row := [row86, row92, row304]

/-- Each row is valid for `B = 278460`. -/
private theorem rows_valid : ∀ row ∈ rows, row.Valid 278460 := by
  decide +kernel

/-- An index in one of the three row progressions gives a normal form. -/
theorem normalForm_of_hit {t : ℕ} (h : t % 86 = 45 ∨ t % 92 = 87 ∨ t % 304 = 133) :
    NormalForm (1 + 278460 * t) := by
  rcases h with h | h | h
  · exact SierpinskiSemiprimeIndexCover.Row.sound_of_mod
      (rows_valid row86 (by simp [rows])) h
  · exact SierpinskiSemiprimeIndexCover.Row.sound_of_mod
      (rows_valid row92 (by simp [rows])) h
  · exact SierpinskiSemiprimeIndexCover.Row.sound_of_mod
      (rows_valid row304 (by simp [rows])) h

/-- The finite table: for each of the three residues `r` modulo `Q = 899149350` and each
`j < 8`, the lift `b = r + Q * j` modulo `8 * Q` hits one of the three rows or is one of the
six remaining residues. -/
private theorem table :
    ∀ r ∈ ([606203037, 857128437, 878038887] : List ℕ), ∀ j ∈ List.range 8,
      (r + 899149350 * j) % 86 = 45 ∨ (r + 899149350 * j) % 92 = 87 ∨
        (r + 899149350 * j) % 304 = 133 ∨
        (r + 899149350 * j) ∈ ([1777188237, 2655427137, 3575486937, 4453725837,
          6252024537, 7172084337] : List ℕ) := by
  decide +kernel

theorem normalForm_or_lifts {t : ℕ}
    (h : t % 899149350 ∈ ([606203037, 857128437, 878038887] : List ℕ)) :
    NormalForm (1 + 278460 * t) ∨
      t % 7193194800 ∈ ([1777188237, 2655427137, 3575486937, 4453725837,
        6252024537, 7172084337] : List ℕ) := by
  have hdvd : (899149350 : ℕ) ∣ 7193194800 := by decide
  have hr : t % 7193194800 % 899149350 = t % 899149350 := Nat.mod_mod_of_dvd t hdvd
  have hb : t % 7193194800 % 899149350 + 899149350 * (t % 7193194800 / 899149350) =
      t % 7193194800 := Nat.mod_add_div _ _
  rw [hr] at hb
  have hlt : t % 7193194800 < 899149350 * 8 := Nat.mod_lt t (by decide)
  have hj : t % 7193194800 / 899149350 < 8 := Nat.div_lt_of_lt_mul hlt
  have htab := table (t % 899149350) h (t % 7193194800 / 899149350) (List.mem_range.2 hj)
  rw [hb] at htab
  rcases htab with h1 | h1 | h1 | h1
  · left
    apply normalForm_of_hit
    left
    rw [← Nat.mod_mod_of_dvd t (by decide : (86 : ℕ) ∣ 7193194800)]
    exact h1
  · left
    apply normalForm_of_hit
    right; left
    rw [← Nat.mod_mod_of_dvd t (by decide : (92 : ℕ) ∣ 7193194800)]
    exact h1
  · left
    apply normalForm_of_hit
    right; right
    rw [← Nat.mod_mod_of_dvd t (by decide : (304 : ℕ) ∣ 7193194800)]
    exact h1
  · right
    exact h1

end SierpinskiOddThreePositive

#print axioms SierpinskiOddThreePositive.normalForm_of_hit
#print axioms SierpinskiOddThreePositive.normalForm_or_lifts
