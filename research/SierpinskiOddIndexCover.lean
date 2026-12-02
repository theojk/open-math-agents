import SierpinskiSemiprimeRow
import Mathlib.Data.Nat.ModEq

/-! Polynomial rows for odd indices with prime denominator congruent to six modulo 23. -/

namespace SierpinskiOddIndexCover

open SierpinskiFiveCofactor (NormalForm)
open SierpinskiSemiprimeIndexCover (Row)

private def rows : List Row := [
  ⟨627, 57, true, [22], [38814795, 426962718], [269], [144293, 1587222], [1]⟩,
  ⟨627, 285, true, [22], [6493181, 14284998], [9], [721467, 1587222], [1]⟩,
  ⟨627, 342, false, [1], [6348891, 11639628], [44], [144293, 264537], [3]⟩,
  ⟨627, 399, false, [4], [5555282, 8729721], [99], [56114, 88179], [1]⟩,
  ⟨1254, 171, true, [8], [11], [19], [1], [2056174, 15078609]⟩,
  ⟨1254, 741, false, [8], [11], [19], [1], [468952, 793611]⟩,
  ⟨1254, 1083, true, [11], [138220583, 160044885], [138220594, 160044885], [1], [5483131, 6348888]⟩,
  ⟨6270, 1767, true, [596413, 2116296], [154127284322, 1093804415379, 1940616978300], [10275192049, 72920435445, 129374465220], [15], [11]⟩,
  ⟨14421, 7125, true, [1], [2277], [134], [17], [23351751, 47263944]⟩,
  ⟨9570, 6237, true, [19140], [3874751266, 5945385537], [427019], [9074, 13923], [2]⟩]

/-- Every row is valid for `B = 278460` and its period divides `Q = 899149350`. -/
private theorem rows_ok : ∀ row ∈ rows, row.Valid 278460 ∧ row.period ∣ 899149350 := by
  decide +kernel

/-- The finite table: for each of the six residues and each `j < 22`, the index
`a = 12 + 75 * (r + 544939 * j)` is even, has `11 ∣ 1 + 278460 * a`, lies in the three
exceptional classes, or is covered by a row. -/
private theorem table :
    ∀ r ∈ ([2577, 78615, 263466, 357421, 453561, 529599] : List ℕ), ∀ j ∈ List.range 22,
      (12 + 75 * (r + 544939 * j)) % 2 = 1 →
      (1 + 278460 * (12 + 75 * (r + 544939 * j))) % 11 ≠ 0 →
      (12 + 75 * (r + 544939 * j)) ∈ ([606203037, 857128437, 878038887] : List ℕ) ∨
        ∃ row ∈ rows, (12 + 75 * (r + 544939 * j)) % row.period = row.residue := by
  decide +kernel

theorem normalForm_or_odd_residue {m : ℕ}
    (h6 : m % 544939 ∈ ([2577, 78615, 263466, 357421, 453561, 529599] : List ℕ))
    (ho : (12 + 75 * m) % 2 = 1)
    (h11 : (1 + 278460 * (12 + 75 * m)) % 11 ≠ 0) :
    NormalForm (1 + 278460 * (12 + 75 * m)) ∨
      (12 + 75 * m) % 899149350 ∈ ([606203037, 857128437, 878038887] : List ℕ) := by
  obtain ⟨r, hr⟩ : ∃ r, r = m % 544939 := ⟨_, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j, j = (m / 544939) % 22 := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = (m / 544939) / 22 := ⟨_, rfl⟩
  rw [← hr] at h6
  have h1 := Nat.mod_add_div m 544939
  have h2 := Nat.mod_add_div (m / 544939) 22
  have hrlt : r < 544939 := by rw [hr]; exact Nat.mod_lt _ (by norm_num)
  have hjlt : j < 22 := by rw [hj]; exact Nat.mod_lt _ (by norm_num)
  have ht : 12 + 75 * m = (12 + 75 * (r + 544939 * j)) + 899149350 * q := by omega
  have halt : 12 + 75 * (r + 544939 * j) < 899149350 := by omega
  have htab := table r h6 j (List.mem_range.2 hjlt)
  generalize 12 + 75 * (r + 544939 * j) = a at htab ht halt
  have hmod : (12 + 75 * m) % 899149350 = a := by omega
  have ha2 : a % 2 = 1 := by
    rw [← hmod, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 899149350)]
    exact ho
  have ha11 : a ≡ (12 + 75 * m) [MOD 11] := by
    change a % 11 = _
    rw [← hmod, Nat.mod_mod_of_dvd _ (by decide : 11 ∣ 899149350)]
  have hprime11 : (1 + 278460 * a) % 11 = (1 + 278460 * (12 + 75 * m)) % 11 :=
    (ha11.mul_left 278460).add_left 1
  rcases htab ha2 (fun h => h11 (hprime11.symm.trans h)) with h3 | ⟨row, hrow, hres⟩
  · right
    rw [hmod]
    exact h3
  · left
    obtain ⟨hv, hd⟩ := rows_ok row hrow
    apply SierpinskiSemiprimeIndexCover.Row.sound_of_mod hv
    rw [← Nat.mod_mod_of_dvd (12 + 75 * m) hd, hmod, hres]

end SierpinskiOddIndexCover

#print axioms SierpinskiOddIndexCover.normalForm_or_odd_residue
