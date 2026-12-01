import SierpinskiSemiprimeRow
import SierpinskiPairSupportArithmetic

namespace SierpinskiIndex345

open SierpinskiSemiprimeIndexCover (Row)
open SierpinskiFiveCofactor (NormalForm)
open SierpinskiPairSupport (HasMinimalTriple minimalTriples tripleProduct)

private def directRows : List (ℕ × Row) := [
  (6, ⟨30, 6, true, [5], [601474, 3007368], [9], [66831, 334152], [1]⟩),
  (6, ⟨30, 24, true, [5], [3742503, 4678128], [14], [267322, 334152], [1]⟩),
  (14, ⟨70, 14, true, [5], [2183127, 10915632], [14], [155938, 779688], [1]⟩),
  (14, ⟨70, 56, true, [5], [5613754, 7017192], [9], [623751, 779688], [1]⟩),
  (14, ⟨210, 112, false, [5], [1247503, 2339064], [54], [23102, 43316], [1]⟩),
  (14, ⟨210, 182, true, [2027191, 2339064], [1902545820254, 4390487928736, 2532972405600], [380509569489, 878098053560, 506594481120], [5], [1]⟩),
  (21, ⟨105, 21, true, [5], [2105158, 10525788], [9], [233907, 1169532], [1]⟩),
  (21, ⟨105, 84, true, [5], [13098759, 16373448], [14], [935626, 1169532], [1]⟩),
  (33, ⟨165, 66, true, [5], [6616210, 16540524], [9], [735135, 1837836], [1]⟩),
  (33, ⟨165, 99, true, [5], [15437823, 25729704], [14], [1102702, 1837836], [1]⟩),
  (209, ⟨3135, 1672, false, [5], [18623407, 34918884], [54], [344878, 646646], [1]⟩),
  (209, ⟨3135, 2717, true, [30263035, 34918884], [424005195390310, 978473491611616, 564503916576600], [84801045130669, 195694705306100, 112900783315320], [5], [1]⟩),
  (437, ⟨2185, 874, true, [5], [136289463, 340723656], [14], [9734962, 24337404], [1]⟩),
  (437, ⟨2185, 1311, true, [5], [131421982, 219036636], [9], [14602443, 24337404], [1]⟩),
  (437, ⟨6555, 437, true, [4867483, 73012212], [10968694556262, 329060760971488, 2467955139413400], [2193739884749, 65812166796740, 493591027882680], [5], [1]⟩),
  (437, ⟨6555, 4807, false, [5], [53542291, 73012212], [54], [991524, 1352078], [1]⟩)]

private theorem directRows_valid : ∀ entry ∈ directRows, entry.2.Valid 278460 := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem finite_cover :
    ∀ triple ∈ minimalTriples, ∀ a : Fin 345,
      let z := tripleProduct triple
      let b := z * a.val
      b % 23 = 0 ∨ b % 115 ∈ ([20, 87, 112] : List ℕ) →
        b % 345 ∈ ([0, 20, 23, 87, 115, 135, 138, 207, 230, 250, 253, 342] : List ℕ) ∨
          ∃ entry ∈ directRows, b % entry.2.period = entry.2.residue ∧
            entry.2.period ∣ z * 345 := by
  simp only [minimalTriples, List.forall_mem_cons, List.forall_mem_nil, and_true]
  -- Reduce one triple at a time to bound the size of each kernel computation.
  repeat' apply And.intro
  all_goals decide +kernel

/-- Within the indicated index classes, a minimal triple forces a normal form
or one of the twelve surviving residues modulo 345. -/
theorem normalForm_or_index345 {t : ℕ} (support : HasMinimalTriple t)
    (h : 23 ∣ t ∨ t % 115 ∈ ([20, 87, 112] : List ℕ)) :
    NormalForm (1 + 278460 * t) ∨
      t % 345 ∈ ([0, 20, 23, 87, 115, 135, 138, 207, 230, 250, 253, 342] : List ℕ) := by
  obtain ⟨triple, htriple, u, rfl⟩ := support
  let z := tripleProduct triple
  let a : Fin 345 := ⟨u % 345, Nat.mod_lt _ (by decide)⟩
  have hindex : z * u = z * a.val + (z * 345) * (u / 345) := by
    calc
      z * u = z * (u % 345 + 345 * (u / 345)) :=
        congrArg (z * ·) (Nat.mod_add_div u 345).symm
      _ = _ := by simp only [a, Nat.mul_add, Nat.mul_assoc]
  have hmod (m : ℕ) (hm : m ∣ z * 345) : (z * u) % m = (z * a.val) % m := by
    rw [hindex, Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hm _),
      Nat.add_zero, Nat.mod_mod]
  change 23 ∣ z * u ∨ (z * u) % 115 ∈ ([20, 87, 112] : List ℕ) at h
  rw [Nat.dvd_iff_mod_eq_zero, hmod 23 (dvd_mul_of_dvd_right (by decide) z),
    hmod 115 (dvd_mul_of_dvd_right (by decide) z)] at h
  rcases finite_cover triple htriple a h with hsurvivor | ⟨entry, hentry, hresidue, hperiod⟩
  · right
    exact (hmod 345 (dvd_mul_left 345 z)).symm ▸ hsurvivor
  · exact Or.inl (Row.sound_of_mod (directRows_valid entry hentry)
      ((hmod _ hperiod).trans hresidue))

#print axioms normalForm_or_index345

end SierpinskiIndex345
