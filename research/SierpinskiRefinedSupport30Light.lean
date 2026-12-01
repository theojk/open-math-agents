import SierpinskiSemiprimeRow
import SierpinskiRefinedSupportArithmetic

/-! An exact-support cover for `gcd t 1009470 = 30` in the progression
`1 + 278460 * t`. Write `t = 30 * u` and lift residues of `u` in the order
23, 19, 7, 11. Only 96 lifts are checked across the four stages. -/

namespace SierpinskiRefinedSupport

open SierpinskiFiveCofactor (NormalForm)
open SierpinskiSemiprimeIndexCover (Row)

private structure CoverRow where
  pair : ℕ
  residue : ℕ
  row : Row

-- The selected row periods are coprime to 30, so projection keeps the period.
private def CoverRow.projection (r : CoverRow) : ProjectedRow :=
  ⟨r.pair, r.row.period, r.row.residue, r.row.period, r.residue⟩

private def CoverRow.Valid (r : CoverRow) : Prop :=
  r.projection.Valid 30 ∧ r.row.Valid (278460 * r.pair)

private instance (r : CoverRow) : Decidable r.Valid := by
  unfold CoverRow.Valid
  infer_instance

private theorem CoverRow.sound {r : CoverRow} {u : ℕ} (hr : r.Valid)
    (hu : u % r.row.period = r.residue) : NormalForm (1 + 278460 * (30 * u)) := by
  have h := Row.sound_of_mod hr.2 (ProjectedRow.hit hr.1 hu)
  have hpair : r.pair * (30 / r.pair) = 30 := hr.1.1
  change NormalForm (1 + (278460 * r.pair) * ((30 / r.pair) * u)) at h
  rwa [Nat.mul_assoc 278460, ← Nat.mul_assoc r.pair, hpair] at h

private def Sieved (u q : ℕ) : Prop :=
  u % q ≠ 0 ∧ (1 + 278460 * (30 * u)) % q ≠ 0

private instance (u q : ℕ) : Decidable (Sieved u q) := by
  unfold Sieved
  infer_instance

private structure Stage where
  ell : ℕ
  remain : List ℕ
  rows : List CoverRow

private def Hit (rows : List CoverRow) (u : ℕ) : Prop :=
  ∃ r ∈ rows, u % r.row.period = r.residue

private instance (rows : List CoverRow) (u : ℕ) : Decidable (Hit rows u) := by
  unfold Hit
  infer_instance

private def Stage.Valid (s : Stage) (m : ℕ) (previous : List ℕ) : Prop :=
  1 < s.ell ∧ (∀ r ∈ s.rows, r.row.period ∣ m * s.ell ∧ r.Valid) ∧
    ∀ a ∈ previous, ∀ i : Fin s.ell, let z := a + m * i.val
      Sieved z s.ell → Hit s.rows z ∨ z ∈ s.remain

private instance (s : Stage) (m : ℕ) (previous : List ℕ) : Decidable (s.Valid m previous) := by
  unfold Stage.Valid
  infer_instance

private theorem Stage.Valid.advance {s : Stage} {u m : ℕ} {previous : List ℕ}
    (h : s.Valid m previous) (hm : 0 < m) (hprev : u % m ∈ previous) (hs : Sieved u s.ell) :
    NormalForm (1 + 278460 * (30 * u)) ∨ u % (m * s.ell) ∈ s.remain := by
  obtain ⟨hell, hrows, htable⟩ := h
  let z := u % (m * s.ell)
  have hz : z < m * s.ell := Nat.mod_lt _ (Nat.mul_pos hm (by omega))
  have hquot : z / m < s.ell :=
    (Nat.div_lt_iff_lt_mul hm).mpr (by simpa only [Nat.mul_comm] using hz)
  have hresidue : u % m + m * (z / m) = z := by
    simpa only [z, Nat.mod_mod_of_dvd _ (dvd_mul_right m s.ell)] using Nat.mod_add_div z m
  have hcheck := htable _ hprev ⟨z / m, hquot⟩
  dsimp only at hcheck
  rw [hresidue] at hcheck
  have hzu : z ≡ u [MOD s.ell] := (Nat.mod_modEq u _).of_dvd (dvd_mul_left s.ell m)
  have hden : 1 + 278460 * (30 * z) ≡ 1 + 278460 * (30 * u) [MOD s.ell] :=
    ((hzu.mul_left 30).mul_left 278460).add_left 1
  have hsz : Sieved z s.ell :=
    ⟨fun hzero => hs.1 (Eq.trans (Eq.symm hzu) hzero),
      fun hzero => hs.2 (Eq.trans (Eq.symm hden) hzero)⟩
  rcases hcheck hsz with ⟨r, hmem, hhit⟩ | hnext
  · obtain ⟨hperiod, hvalid⟩ := hrows r hmem
    exact Or.inl (CoverRow.sound hvalid ((Nat.mod_mod_of_dvd u hperiod).symm.trans hhit))
  · exact Or.inr hnext

-- Selected coefficient rows from `sierpinski_factor_pair_candidates.json`, also
-- present in `SierpinskiFactorPairCover`. Each entry pairs the source row with
-- its factor-pair product and its residue after projection onto u.
private def stage23 : Stage where
  ell := 23
  remain := [16]
  rows := [
    ⟨6, 1, ⟨23, 5, true, [1], [23], [4], [6], [290567, 1336608]⟩⟩,
    ⟨6, 2, ⟨23, 10, true, [23], [6513543, 14981148], [269], [24214, 55692], [6]⟩⟩,
    ⟨6, 3, ⟨23, 15, false, [2], [2506147, 3842748], [69], [36321, 55692], [1]⟩⟩,
    ⟨10, 4, ⟨23, 12, false, [1], [23], [4], [6], [290567, 556920]⟩⟩,
    ⟨10, 5, ⟨23, 15, false, [10], [417693, 640458], [299], [1397, 2142], [2]⟩⟩,
    ⟨6, 6, ⟨23, 7, true, [23], [915286, 3007368], [9], [101701, 334152], [1]⟩⟩,
    ⟨6, 7, ⟨23, 12, false, [2], [286417, 548964], [69], [4151, 7956], [7]⟩⟩,
    ⟨6, 8, ⟨23, 17, true, [23], [72612685, 98240688], [294], [246982, 334152], [1]⟩⟩,
    ⟨6, 9, ⟨23, 22, true, [23], [3142966, 3285828], [59], [53271, 55692], [6]⟩⟩,
    ⟨6, 11, ⟨23, 9, true, [1242], [652565, 1667666], [539], [1213, 3094], [2]⟩⟩,
    ⟨6, 12, ⟨23, 14, false, [14], [334153, 548964], [69], [4843, 7956], [1]⟩⟩,
    ⟨6, 13, ⟨23, 19, false, [3], [1058158, 1280916], [299], [3539, 4284], [2]⟩⟩,
    ⟨6, 14, ⟨23, 1, false, [1], [334166, 7685496], [69], [4843, 111384], [1]⟩⟩,
    ⟨6, 15, ⟨23, 6, false, [1], [286418, 1097928], [69], [4151, 15912], [7]⟩⟩,
    ⟨10, 17, ⟨23, 5, true, [23], [6537757, 30073680], [54], [121070, 556920], [1]⟩⟩,
    ⟨10, 18, ⟨23, 8, false, [5], [891130, 2561832], [1449], [615, 1768], [1]⟩⟩,
    ⟨10, 19, ⟨23, 11, true, [1225282, 2561832], [25901396863, 108312366968, 113232974400], [5180524429, 21662985760, 22646594880], [5], [1]⟩⟩,
    ⟨6, 20, ⟨23, 8, false, [1], [23], [24], [1], [116227, 334152]⟩⟩,
    ⟨6, 21, ⟨23, 13, true, [23], [9254558, 16373448], [49], [188869, 334152], [1]⟩⟩,
    ⟨6, 22, ⟨23, 18, false, [7], [859250, 1097928], [69], [12453, 15912], [1]⟩⟩]

private def stage19 : Stage where
  ell := 19
  remain := [269, 338, 407]
  rows := [
    ⟨6, 1, ⟨19, 5, false, [1], [1670764, 6348888], [19], [87935, 334152], [1]⟩⟩,
    ⟨6, 2, ⟨19, 10, false, [5], [669979, 1272960], [41874, 79560], [16], [1]⟩⟩,
    ⟨6, 4, ⟨19, 1, false, [4], [83539, 1587222], [19], [4397, 83538], [1]⟩⟩,
    ⟨6, 5, ⟨19, 6, false, [1], [1002458, 3174444], [19], [52761, 167076], [2]⟩⟩,
    ⟨10, 6, ⟨19, 18, true, [5012282, 5290740], [13222611223257, 27914395623660, 14732594604000], [13222616235539, 27914400914400, 14732594604000], [1], [2]⟩⟩,
    ⟨10, 7, ⟨19, 2, true, [556922, 5290740], [163242661017, 3101604711660, 14732594604000], [163243217939, 3101610002400, 14732594604000], [1], [2]⟩⟩,
    ⟨6, 9, ⟨19, 7, true, [19], [1723521, 4678128], [14], [123110, 334152], [1]⟩⟩,
    ⟨6, 10, ⟨19, 12, false, [2], [1002457, 1587222], [19], [52761, 83538], [2]⟩⟩,
    ⟨6, 12, ⟨19, 3, true, [19], [6806150, 43105608], [129], [52761, 334152], [1]⟩⟩,
    ⟨6, 13, ⟨19, 8, false, [2], [1336610, 3174444], [19], [70348, 167076], [1]⟩⟩,
    ⟨6, 14, ⟨19, 13, false, [16], [272179, 397800], [54439, 79560], [5], [1]⟩⟩,
    ⟨10, 17, ⟨19, 13, true, [1809991, 2645370], [3448490211147, 10080199231830, 7366297302000], [1724246010569, 5040100938600, 3683148651000], [2], [2]⟩⟩,
    ⟨6, 246, ⟨437, 356, true, [46], [1440019253, 1767664080], [1440019299, 1767664080], [1], [2586046, 3174444]⟩⟩,
    ⟨10, 315, ⟨437, 71, false, [23], [859594, 5290740], [19], [45243, 278460], [2]⟩⟩]

private def stage7 : Stage where
  ell := 7
  remain := [1649, 2454, 2523]
  rows := [
    ⟨10, 1, ⟨7, 3, true, [334154, 779688], [56968490191, 265852142712, 310159886400], [11393764869, 53170584480, 62031977280], [5], [1]⟩⟩,
    ⟨6, 2, ⟨7, 3, true, [49], [1411622, 3293784], [69], [20459, 47736], [1]⟩⟩,
    ⟨6, 5, ⟨7, 4, false, [2], [668309, 1169532], [49], [13639, 23868], [1]⟩⟩,
    ⟨6, 6, ⟨7, 2, true, [334157, 1169532], [22787604751, 159512015988, 279143897760], [11393969454, 79756592760, 139571948880], [2], [1]⟩⟩,
    ⟨6, 3, ⟨133, 15, true, [147], [186637, 1654848], [104], [1796, 15912], [19]⟩⟩,
    ⟨6, 46, ⟨133, 97, true, [147], [229070948, 314086968], [19739], [11605, 15912], [19]⟩⟩,
    ⟨6, 122, ⟨133, 78, false, [19], [1371785, 2339064], [294], [4666, 7956], [1]⟩⟩]

private def stage11 : Stage where
  ell := 11
  remain := []
  rows := [
    ⟨6, 3, ⟨11, 4, true, [22], [16343073, 44943444], [269], [60755, 167076], [1]⟩⟩,
    ⟨6, 4, ⟨11, 9, true, [22], [1230287, 1503684], [9], [136701, 167076], [1]⟩⟩,
    ⟨6, 7, ⟨11, 2, false, [1], [222771, 1225224], [44], [5063, 27846], [3]⟩⟩,
    ⟨6, 10, ⟨11, 6, false, [4], [501233, 918918], [99], [5063, 9282], [1]⟩⟩,
    ⟨6, 60, ⟨77, 69, false, [833], [27679, 30888], [594], [48, 52], [1]⟩⟩,
    ⟨6, 67, ⟨77, 27, false, [18], [250617, 714714], [539], [465, 1326], [2]⟩⟩,
    ⟨6, 34, ⟨209, 170, true, [1463], [84218638, 103539384], [2169], [38829, 47736], [1]⟩⟩,
    ⟨10, 53, ⟨209, 159, true, [561], [10587985, 13917540], [2549], [4154, 5460], [38]⟩⟩,
    ⟨10, 72, ⟨209, 7, false, [11], [177202, 5290740], [19], [9327, 278460], [2]⟩⟩,
    ⟨6, 79, ⟨209, 186, true, [3271175, 3675672], [3850586344959, 8653464534078, 4861756219320], [3850589616134, 8653468209750, 4861756219320], [1], [19]⟩⟩,
    ⟨6, 148, ⟨209, 113, true, [209], [443354155, 820009008], [2454], [180666, 334152], [1]⟩⟩,
    ⟨6, 167, ⟨209, 208, true, [418], [171098615, 171921204], [1029], [166277, 167076], [1]⟩⟩,
    ⟨10, 174, ⟨209, 104, false, [1], [3048407, 6126120], [264], [11547, 23205], [19]⟩⟩,
    ⟨10, 193, ⟨209, 161, false, [1], [8151284, 10581480], [19], [429015, 556920], [11]⟩⟩]

private theorem stage23_valid : stage23.Valid 1 [0] := by decide
private theorem stage19_valid : stage19.Valid 23 stage23.remain := by decide
private theorem stage7_valid : stage7.Valid 437 stage19.remain := by decide
private theorem stage11_valid : stage11.Valid 3059 stage7.remain := by decide

private theorem sieved_of_prime_and_coprime {u q : ℕ}
    (hp : (1 + 278460 * (30 * u)).Prime) (hc : u.Coprime 33649)
    (hdiv : q ∣ 33649) (hq : 1 < q) (hsmall : q < 278460) : Sieved u q := by
  have hu : u ≠ 0 := by
    rintro rfl
    exact Nat.not_prime_one hp
  constructor
  · intro hzero
    have hg := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hzero) hdiv
    rw [hc.gcd_eq_one] at hg
    exact (by omega : q ≠ 1) (Nat.dvd_one.mp hg)
  · intro hzero
    have he := ((Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hzero)).resolve_left (by omega)
    omega

private theorem normalForm_of_coprime {u : ℕ}
    (hp : (1 + 278460 * (30 * u)).Prime) (hc : u.Coprime 33649) :
    NormalForm (1 + 278460 * (30 * u)) := by
  have sieve (q : ℕ) := sieved_of_prime_and_coprime (q := q) hp hc
  rcases stage23_valid.advance (by decide) (by simp [Nat.mod_one])
      (sieve 23 (by decide) (by decide) (by decide))
    with h | h23
  · exact h
  rcases stage19_valid.advance (by decide) h23 (sieve 19 (by decide) (by decide) (by decide))
    with h | h19
  · exact h
  rcases stage7_valid.advance (by decide) h19 (sieve 7 (by decide) (by decide) (by decide))
    with h | h7
  · exact h
  exact (stage11_valid.advance (by decide) h7 (sieve 11 (by decide) (by decide) (by decide)))
    |>.resolve_right (by simp [stage11])

/-- A prime in the progression has a normal form when `gcd t 1009470 = 30`. -/
theorem normalForm_of_gcd_eq_30 {t : ℕ}
    (hp : (1 + 278460 * t).Prime) (hg : t.gcd 1009470 = 30) :
    NormalForm (1 + 278460 * t) := by
  have hd : 30 ∣ t := hg ▸ Nat.gcd_dvd_left t 1009470
  obtain ⟨u, rfl⟩ := hd
  have hc : u.Coprime 33649 := by
    change u.gcd 33649 = 1
    change (30 * u).gcd (30 * 33649) = 30 at hg
    rw [Nat.gcd_mul_left] at hg
    omega
  exact normalForm_of_coprime hp hc

#print axioms normalForm_of_gcd_eq_30

end SierpinskiRefinedSupport
