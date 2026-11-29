import SierpinskiFiveCofactor
import SierpinskiPrimeIndexCover
import Mathlib.Tactic

/-! Normal forms for the semiprime indices in the progression `1 + 278460 * t`.
The certificate rows come from the independently checked all-six cover
(SHA256 `1ee7a2d7714f7d644fe2cf39c7a0b9c1223d002e2a6f36a693c476fa5c13a9da`).
Lean verifies the polynomial identities and the residue tables by reduction. -/

namespace SierpinskiSemiprimeIndexCover

open SierpinskiFiveCofactor (NormalForm)

-- Coefficients are listed in ascending order, with trailing zeros omitted in the data.
private def polyAdd : List ℕ → List ℕ → List ℕ
  | [], bs => bs
  | as, [] => as
  | a :: as, b :: bs => (a + b) :: polyAdd as bs

private def polyMul : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | a :: as, bs => polyAdd (bs.map (a * ·)) (0 :: polyMul as bs)

private def eval (u : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: as => a + u * eval u as

private theorem eval_add (u : ℕ) (as bs : List ℕ) :
    eval u (polyAdd as bs) = eval u as + eval u bs := by
  induction as generalizing bs with
  | nil => simp [polyAdd, eval]
  | cons a as ih =>
    cases bs with
    | nil => simp [polyAdd, eval]
    | cons b bs =>
      simp only [polyAdd, eval, ih]
      ring

private theorem eval_scale (u a : ℕ) (bs : List ℕ) :
    eval u (bs.map (a * ·)) = a * eval u bs := by
  induction bs with
  | nil => simp [eval]
  | cons b bs ih =>
    simp only [List.map_cons, eval, ih]
    ring

private theorem eval_mul (u : ℕ) (as bs : List ℕ) :
    eval u (polyMul as bs) = eval u as * eval u bs := by
  induction as with
  | nil => simp [polyMul, eval]
  | cons a as ih =>
    simp only [polyMul, eval_add, eval_scale, eval, ih, zero_add]
    ring

private theorem eval_pos (u : ℕ) {as : List ℕ} (h : 0 < as.headD 0) : 0 < eval u as := by
  cases as with
  | nil => simp at h
  | cons a as =>
    change 0 < a at h
    exact Nat.lt_of_lt_of_le h (Nat.le_add_right _ _)

structure Row where
  period : ℕ
  residue : ℕ
  typeI : Bool
  r : List ℕ
  s : List ℕ
  k : List ℕ
  h : List ℕ
  w : List ℕ

-- Period zero encodes a finite witness at the index given by the residue.
private def Row.parameter (B : ℕ) (row : Row) : List ℕ :=
  if row.period = 0 then [1 + B * row.residue] else [1 + B * row.residue, B * row.period]

private theorem Row.eval_parameter (B u : ℕ) (row : Row) :
    eval u (row.parameter B) = 1 + B * (row.residue + row.period * u) := by
  by_cases h : row.period = 0
  · simp [Row.parameter, eval, h]
  · simp [Row.parameter, eval, h]
    ring

private def Row.Valid (B : ℕ) (row : Row) : Prop :=
  0 < row.r.headD 0 ∧ 0 < row.s.headD 0 ∧ 0 < row.k.headD 0 ∧
    polyAdd row.r row.s = polyMul row.k row.h ∧
    (if row.typeI then polyAdd (polyMul (row.parameter B) row.k) [1]
      else polyAdd (row.parameter B) row.k) =
    polyMul (polyMul (polyMul [5] row.r) row.s) row.w

private instance (B : ℕ) (row : Row) : Decidable (row.Valid B) := by
  unfold Row.Valid
  infer_instance

private theorem Row.sound {B : ℕ} {row : Row} (h : row.Valid B) (u : ℕ) :
    NormalForm (1 + B * (row.residue + row.period * u)) := by
  rcases h with ⟨hr, hs, hk, hsum, hdiv⟩
  have he := congrArg (eval u) hsum
  simp only [eval_add, eval_mul] at he
  refine ⟨eval u row.r, eval u row.s, eval u row.k, eval_pos u hr, eval_pos u hs,
    eval_pos u hk, ⟨eval u row.h, he⟩, ?_⟩
  by_cases ht : row.typeI
  · rw [if_pos ht] at hdiv
    right
    refine ⟨eval u row.w, ?_⟩
    simpa [eval_add, eval_mul, Row.eval_parameter, eval] using congrArg (eval u) hdiv
  · rw [if_neg ht] at hdiv
    left
    refine ⟨eval u row.w, ?_⟩
    simpa [eval_add, eval_mul, Row.eval_parameter, eval] using congrArg (eval u) hdiv

private def Hit (rows : List Row) (n : ℕ) : Prop :=
  ∃ row ∈ rows, n % row.period = row.residue

private instance (rows : List Row) (n : ℕ) : Decidable (Hit rows n) := by
  unfold Hit
  infer_instance

/-- The polynomial rows and surviving residues for one modulus lift. -/
structure ResidueStage where
  ell : ℕ
  remain : List ℕ
  rows : List Row

/-- Every compatible lift either hits a valid polynomial row or survives the stage. -/
def ResidueStage.Valid (B m : ℕ) (prev : List ℕ) (s : ResidueStage) : Prop :=
  1 < s.ell ∧
  (∀ row ∈ s.rows, row.period ∣ m * s.ell ∧ row.Valid B) ∧
  ∀ a ∈ prev, ∀ i : Fin s.ell, let z := a + m * i.val
    z % s.ell ≠ 0 → (1 + B * z) % s.ell ≠ 0 → Hit s.rows z ∨ z ∈ s.remain

instance (B m : ℕ) (prev : List ℕ) (s : ResidueStage) :
    Decidable (s.Valid B m prev) := by
  unfold ResidueStage.Valid
  infer_instance

/-- A cofactor and denominator both nonzero modulo the new factor advance one stage. -/
theorem ResidueStage.Valid.advance {B n m : ℕ} {prev : List ℕ} {s : ResidueStage}
    (h : s.Valid B m prev) (hm : 0 < m) (hprev : n % m ∈ prev)
    (hn : n % s.ell ≠ 0) (hp : (1 + B * n) % s.ell ≠ 0) :
    NormalForm (1 + B * n) ∨ n % (m * s.ell) ∈ s.remain := by
  rcases h with ⟨hell, hrows, htable⟩
  let z := n % (m * s.ell)
  have hz : z < m * s.ell := Nat.mod_lt _ (Nat.mul_pos hm (by omega))
  have hquot : z / m < s.ell :=
    (Nat.div_lt_iff_lt_mul hm).mpr (by simpa [Nat.mul_comm] using hz)
  have hr : z % m + m * (z / m) = z := Nat.mod_add_div z m
  change (n % (m * s.ell)) % m + m * (z / m) = z at hr
  rw [Nat.mod_mod_of_dvd n (dvd_mul_right m s.ell)] at hr
  have ht := htable _ hprev ⟨z / m, hquot⟩
  dsimp only at ht
  rw [hr] at ht
  have he : z ≡ n [MOD s.ell] := (Nat.mod_modEq n _).of_dvd (dvd_mul_left s.ell m)
  have hep : 1 + B * z ≡ 1 + B * n [MOD s.ell] := (he.mul_left B).add_left 1
  rcases ht (fun h => hn (Eq.trans (Eq.symm he) h)) (fun h => hp (Eq.trans (Eq.symm hep) h)) with hit | next
  · rcases hit with ⟨row, hmem, hhit⟩
    have ⟨hper, hvalid⟩ := hrows _ hmem
    change (n % (m * s.ell)) % row.period = row.residue at hhit
    rw [Nat.mod_mod_of_dvd n hper] at hhit
    have hindex := Nat.mod_add_div n row.period
    rw [hhit] at hindex
    left
    rw [← hindex]
    exact Row.sound hvalid (n / row.period)
  · exact Or.inr next

structure Stage where
  ell : ℕ
  remain : List ℕ
  rows : List Row
  finite : Row

private def Stage.residueStage (s : Stage) : ResidueStage :=
  ⟨s.ell, s.remain, s.rows⟩

private def Stage.Valid (B m : ℕ) (prev : List ℕ) (s : Stage) : Prop :=
  s.ell < B ∧ s.finite.period = 0 ∧ s.finite.residue = s.ell ∧ s.finite.Valid B ∧
    s.residueStage.Valid B m prev

private instance (B m : ℕ) (prev : List ℕ) (s : Stage) :
    Decidable (s.Valid B m prev) := by
  unfold Stage.Valid
  infer_instance

def modulus : List Stage → ℕ
  | [] => 1
  | s :: ss => s.ell * modulus ss

/-- Each stage covers or forwards every viable residue, ending at the specified list. -/
def CoverValid (B m : ℕ) (prev : List ℕ) (stages : List Stage)
    (terminal : List ℕ := []) : Prop :=
  match stages with
  | [] => prev = terminal
  | s :: ss => s.Valid B m prev ∧ CoverValid B (m * s.ell) s.remain ss terminal

instance (B m : ℕ) (prev : List ℕ) (stages : List Stage) (terminal : List ℕ) :
    Decidable (CoverValid B m prev stages terminal) := by
  induction stages generalizing m prev with
  | nil =>
    change Decidable (prev = terminal)
    infer_instance
  | cons s ss ih =>
    change Decidable (s.Valid B m prev ∧ CoverValid B (m * s.ell) s.remain ss terminal)
    exact @instDecidableAnd _ _ (inferInstance) (ih _ _)

private theorem cover_sound {B n m : ℕ} {prev terminal : List ℕ} {stages : List Stage}
    (h : CoverValid B m prev stages terminal) (hm : 0 < m) (hprev : n % m ∈ prev)
    (hp : (1 + B * n).Prime)
    (hindex : ∀ ell, ell ∣ modulus stages → 1 < ell → n % ell = 0 → n = ell) :
    NormalForm (1 + B * n) ∨ n % (m * modulus stages) ∈ terminal := by
  induction stages generalizing m prev with
  | nil =>
    change prev = terminal at h
    exact Or.inr (by simpa [modulus, h] using hprev)
  | cons s ss ih =>
    change s.Valid B m prev ∧ CoverValid B (m * s.ell) s.remain ss terminal at h
    obtain ⟨hstage, hrest⟩ := h
    rcases hstage with ⟨hB, hperiod, hresidue, hfinite, hstep⟩
    have hell : 1 < s.ell := hstep.1
    by_cases hn : n % s.ell = 0
    · have he := hindex s.ell (dvd_mul_right _ _) hell hn
      left
      simpa [he, hperiod, hresidue] using Row.sound hfinite 0
    · have hpmod : (1 + B * n) % s.ell ≠ 0 := by
        intro hz
        have he := ((Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hz)).resolve_left (by omega)
        have hnpos : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
        have hBn : B ≤ B * n := by simpa using Nat.mul_le_mul_left B hnpos
        omega
      rcases hstep.advance hm hprev hn hpmod with hform | hnext
      · exact Or.inl hform
      · simpa only [Stage.residueStage, modulus, ← Nat.mul_assoc] using
          ih hrest (Nat.mul_pos hm (by omega)) hnext
            (fun ell hd => hindex ell (hd.trans (dvd_mul_left _ _)))

/-- A prime or coprime cofactor has a normal form unless it reaches a terminal residue. -/
theorem cover_prime_or_coprime {B n : ℕ} {stages : List Stage} {terminal : List ℕ}
    (h : CoverValid B 1 [0] stages terminal) (hp : (1 + B * n).Prime)
    (hn : n.Prime ∨ n.Coprime (modulus stages)) :
    NormalForm (1 + B * n) ∨ n % modulus stages ∈ terminal := by
  have hindex (ell : ℕ) (hd : ell ∣ modulus stages) (hell : 1 < ell)
      (hz : n % ell = 0) : n = ell := by
    have hne : ell ≠ 1 := by omega
    have hdiv := Nat.dvd_of_mod_eq_zero hz
    rcases hn with hn | hc
    · exact (((Nat.dvd_prime hn).mp hdiv).resolve_left hne).symm
    · have hg := Nat.dvd_gcd hdiv hd
      rw [hc.gcd_eq_one] at hg
      exact (hne (Nat.dvd_one.mp hg)).elim
  simpa only [one_mul] using cover_sound h (by decide) (by simp [Nat.mod_one]) hp hindex

private theorem cover_coprime {B n : ℕ} {stages : List Stage}
    (h : CoverValid B 1 [0] stages) (hp : (1 + B * n).Prime)
    (hc : n.Coprime (modulus stages)) : NormalForm (1 + B * n) :=
  (cover_prime_or_coprime h hp (Or.inr hc)).resolve_right (by simp)

private theorem cover_prime {B n : ℕ} {stages : List Stage}
    (h : CoverValid B 1 [0] stages) (hp : (1 + B * n).Prime)
    (hn : n.Prime) : NormalForm (1 + B * n) :=
  (cover_prime_or_coprime h hp (Or.inl hn)).resolve_right (by simp)

-- The rows encode the period, residue, type-I flag, and coefficients of r, s, k, h, w.
set_option maxRecDepth 4096

private def stages2 : List Stage := [
  ⟨3, [1, 2], [], ⟨0, 3, false, [1], [19], [4], [5], [17587]⟩⟩,
  ⟨5, [4, 14], [
      ⟨5, 2, true, [5], [623751, 1559376], [14], [44554, 111384], [1]⟩,
      ⟨5, 3, true, [5], [601474, 1002456], [9], [66831, 111384], [1]⟩,
      ⟨15, 1, true, [22279, 334152], [229771166, 6892788448, 51693314400], [45958689, 1378624520, 10338662880], [5], [1]⟩,
      ⟨15, 11, false, [5], [245047, 334152], [54], [4538, 6188], [1]⟩],
    ⟨0, 5, false, [1], [103], [4], [26], [5407]⟩⟩,
  ⟨7, [4, 59, 74, 94], [
      ⟨7, 5, false, [2], [278465, 389844], [49], [5683, 7956], [1]⟩,
      ⟨7, 6, true, [334157, 389844], [22787604751, 53170671996, 31015988640], [11393969454, 26585530920, 15507994320], [2], [1]⟩,
      ⟨35, 9, false, [5], [200503, 779688], [294], [682, 2652], [1]⟩,
      ⟨35, 29, true, [646039, 779688], [35489693206, 85663991712, 51693314400], [7098067849, 17132954280, 10338662880], [5], [1]⟩],
    ⟨0, 7, false, [1], [883], [4], [221], [883]⟩⟩,
  ⟨11, [74, 829], [
      ⟨11, 5, true, [22], [227831, 501228], [9], [25317, 55692], [1]⟩,
      ⟨11, 6, false, [1], [222771, 408408], [44], [5063, 9282], [3]⟩,
      ⟨11, 7, false, [4], [194927, 306306], [99], [1969, 3094], [1]⟩,
      ⟨33, 19, false, [1], [302345, 525096], [594], [509, 884], [7]⟩,
      ⟨33, 26, false, [17], [24337, 30888], [594], [41, 52], [7]⟩,
      ⟨55, 9, false, [5], [66831, 408408], [44], [1519, 9282], [3]⟩,
      ⟨55, 14, true, [110], [1828723, 7184268], [129], [14177, 55692], [1]⟩,
      ⟨55, 24, false, [2], [55], [19], [3], [24302, 55692]⟩,
      ⟨55, 34, false, [1], [252471, 408408], [44], [5738, 9282], [15]⟩,
      ⟨77, 4, false, [18], [12379, 238238], [539], [23, 442], [2]⟩,
      ⟨77, 52, false, [3], [965346, 1429428], [539], [1791, 2652], [2]⟩],
    ⟨0, 11, true, [1], [211], [4], [53], [23227]⟩⟩,
  ⟨19, [], [
      ⟨19, 1, false, [16], [6979, 132600], [1399, 26520], [5], [1]⟩,
      ⟨19, 2, true, [19], [164145, 1559376], [14], [11726, 111384], [1]⟩,
      ⟨19, 3, false, [4], [83539, 529074], [19], [4397, 27846], [1]⟩,
      ⟨19, 5, false, [2], [278462, 1058148], [19], [14656, 55692], [1]⟩,
      ⟨19, 9, true, [19], [6806150, 14368536], [129], [52761, 111384], [1]⟩,
      ⟨19, 15, false, [1], [1670764, 2116296], [19], [87935, 111384], [1]⟩,
      ⟨19, 17, false, [2], [473383, 529074], [19], [24915, 27846], [2]⟩,
      ⟨19, 18, false, [1], [1002458, 1058148], [19], [52761, 55692], [2]⟩,
      ⟨57, 52, true, [27], [496777, 544544], [44], [11291, 12376], [19]⟩,
      ⟨95, 4, false, [1], [44554, 1058148], [19], [2345, 55692], [10]⟩,
      ⟨95, 29, false, [5], [323014, 1058148], [19], [17001, 55692], [2]⟩,
      ⟨95, 49, false, [5], [1091564, 2116296], [19], [57451, 111384], [1]⟩,
      ⟨95, 64, true, [35], [1114845, 1654848], [104], [10720, 15912], [19]⟩,
      ⟨95, 84, false, [1], [1871252, 2116296], [19], [98487, 111384], [5]⟩,
      ⟨95, 89, true, [991318, 1058148], [2586081580061, 5520847147452, 2946518920800], [2586082571379, 5520848205600, 2946518920800], [1], [10]⟩,
      ⟨133, 25, true, [147], [19679636, 104695656], [19739], [997, 5304], [19]⟩,
      ⟨133, 101, false, [19], [592097, 779688], [294], [2014, 2652], [1]⟩,
      ⟨209, 52, false, [1], [827430, 3325608], [209], [3959, 15912], [7]⟩,
      ⟨209, 92, true, [1463], [15192382, 34513128], [2169], [7005, 15912], [1]⟩,
      ⟨209, 206, true, [418], [56484479, 57307068], [1029], [54893, 55692], [1]⟩],
    ⟨0, 19, false, [1], [71], [4], [18], [29807]⟩⟩]

private theorem stages2_valid : CoverValid (278460 * 2) 1 [0] stages2 := by
  decide

/-- Cover for the factor 2 when the other factor is coprime to 21945. -/
theorem normalForm_of_index_coprime_q2 {n : ℕ}
    (hp : (1 + (278460 * 2) * n).Prime) (hc : n.Coprime 21945) :
    NormalForm (1 + (278460 * 2) * n) :=
  cover_coprime stages2_valid hp hc

/-- Cover for the factor 2 and any prime second factor. -/
theorem normalForm_of_prime_index_q2 {n : ℕ}
    (hp : (1 + (278460 * 2) * n).Prime) (hn : n.Prime) :
    NormalForm (1 + (278460 * 2) * n) :=
  cover_prime stages2_valid hp hn

private def stages3 : List Stage := [
  ⟨2, [1], [], ⟨0, 2, false, [1], [19], [4], [5], [17587]⟩⟩,
  ⟨5, [1, 9], [
      ⟨5, 2, true, [5], [601474, 1503684], [9], [66831, 167076], [1]⟩,
      ⟨5, 3, true, [5], [1403439, 2339064], [14], [100246, 167076], [1]⟩],
    ⟨0, 5, false, [1], [59], [4], [15], [14159]⟩⟩,
  ⟨7, [9, 51, 59], [
      ⟨7, 1, false, [2], [83543, 584766], [49], [1705, 11934], [1]⟩,
      ⟨7, 4, true, [334157, 584766], [22787604751, 79756007994, 69785974440], [11393969454, 39878296380, 34892987220], [2], [1]⟩,
      ⟨7, 6, true, [49], [1411622, 1646892], [69], [20459, 23868], [1]⟩,
      ⟨14, 5, false, [7], [17049, 47736], [104], [164, 459], [7]⟩,
      ⟨35, 31, true, [1035883, 1169532], [91245017662, 206035959168, 116309957400], [18249210709, 41207425740, 23261991480], [5], [1]⟩],
    ⟨0, 7, true, [1], [83], [4], [21], [56363]⟩⟩,
  ⟨11, [219, 681], [
      ⟨11, 1, false, [4], [41774, 459459], [99], [422, 4641], [1]⟩,
      ⟨11, 4, false, [1], [222771, 612612], [44], [5063, 13923], [3]⟩,
      ⟨11, 7, true, [22], [478445, 751842], [9], [53163, 83538], [1]⟩,
      ⟨11, 8, true, [22], [16343073, 22471722], [269], [60755, 83538], [1]⟩,
      ⟨22, 5, false, [8], [11], [19], [1], [9493, 41769]⟩,
      ⟨22, 9, true, [11], [3445943, 8423415], [3445954, 8423415], [1], [136699, 334152]⟩,
      ⟨22, 13, true, [8], [11], [19], [1], [468952, 793611]⟩,
      ⟨55, 6, false, [5], [66831, 612612], [44], [1519, 13923], [3]⟩,
      ⟨77, 9, false, [3], [250632, 2144142], [539], [465, 3978], [2]⟩,
      ⟨77, 17, true, [49], [179165, 811512], [34], [5271, 23868], [11]⟩,
      ⟨110, 39, true, [39493, 111384], [675774617, 3811950441, 5375670300], [45054274, 254137455, 358378020], [15], [11]⟩,
      ⟨154, 87, false, [4], [1816965, 3216213], [539], [3371, 5967], [2]⟩],
    ⟨0, 11, true, [1], [79], [4], [20], [93055]⟩⟩,
  ⟨19, [], [
      ⟨19, 2, false, [4], [83539, 793611], [19], [4397, 41769], [1]⟩,
      ⟨19, 5, false, [2], [208846, 793611], [19], [10992, 41769], [2]⟩,
      ⟨19, 6, true, [19], [6806150, 21552804], [129], [52761, 167076], [1]⟩,
      ⟨19, 7, false, [16], [73279, 198900], [14659, 39780], [5], [1]⟩,
      ⟨19, 10, false, [1], [1670764, 3174444], [19], [87935, 167076], [1]⟩,
      ⟨19, 12, false, [1], [1002458, 1587222], [19], [52761, 83538], [2]⟩,
      ⟨19, 16, false, [2], [1336610, 1587222], [19], [70348, 83538], [1]⟩,
      ⟨38, 3, false, [8], [62654, 793611], [19], [3298, 41769], [1]⟩,
      ⟨38, 9, true, [8], [171], [179], [1], [196754, 830739]⟩,
      ⟨38, 15, false, [4], [313268, 793611], [19], [16488, 41769], [2]⟩,
      ⟨95, 1, false, [5], [33416, 3174444], [19], [1759, 167076], [1]⟩,
      ⟨95, 11, true, [35], [287421, 2482272], [104], [2764, 23868], [19]⟩,
      ⟨95, 51, false, [5], [852088, 1587222], [19], [44847, 83538], [2]⟩,
      ⟨95, 56, false, [1], [1871252, 3174444], [19], [98487, 167076], [5]⟩,
      ⟨95, 66, false, [1], [1102702, 1587222], [19], [58037, 83538], [10]⟩,
      ⟨133, 23, false, [19], [202253, 1169532], [294], [688, 3978], [1]⟩,
      ⟨133, 30, true, [147], [186637, 827424], [104], [1796, 7956], [19]⟩,
      ⟨133, 58, false, [19], [510022, 1169532], [49], [10409, 23868], [1]⟩,
      ⟨209, 32, true, [418], [10859141, 70923762], [849], [12791, 83538], [1]⟩,
      ⟨209, 109, false, [7], [1300809, 2494206], [209], [6224, 11934], [2]⟩,
      ⟨209, 131, true, [1463], [32448946, 51769692], [2169], [14961, 23868], [1]⟩,
      ⟨209, 208, false, [6], [827425, 831402], [209], [3959, 3978], [7]⟩],
    ⟨0, 19, false, [1], [10142], [9], [1127], [313]⟩⟩]

private theorem stages3_valid : CoverValid (278460 * 3) 1 [0] stages3 := by
  decide

/-- Cover for the factor 3 when the other factor is coprime to 14630. -/
theorem normalForm_of_index_coprime_q3 {n : ℕ}
    (hp : (1 + (278460 * 3) * n).Prime) (hc : n.Coprime 14630) :
    NormalForm (1 + (278460 * 3) * n) :=
  cover_coprime stages3_valid hp hc

/-- Cover for the factor 3 and any prime second factor. -/
theorem normalForm_of_prime_index_q3 {n : ℕ}
    (hp : (1 + (278460 * 3) * n).Prime) (hn : n.Prime) :
    NormalForm (1 + (278460 * 3) * n) :=
  cover_prime stages3_valid hp hn

private def stages5 : List Stage := [
  ⟨2, [1], [], ⟨0, 2, false, [1], [103], [4], [26], [5407]⟩⟩,
  ⟨3, [1, 5], [], ⟨0, 3, false, [1], [59], [4], [15], [14159]⟩⟩,
  ⟨7, [11, 25], [
      ⟨7, 1, true, [139235, 974610], [3956265913, 55386708390, 193849929000], [1978202574, 27693841500, 96924964500], [2], [1]⟩,
      ⟨7, 2, false, [2], [278465, 974610], [49], [5683, 19890], [1]⟩,
      ⟨7, 5, false, [5], [278462, 389844], [49], [5683, 7956], [1]⟩,
      ⟨7, 6, true, [334154, 389844], [56968490191, 132926071356, 77539971600], [11393764869, 26585292240, 15507994320], [5], [1]⟩,
      ⟨14, 3, false, [7], [17049, 79560], [104], [164, 765], [7]⟩],
    ⟨0, 7, false, [1], [523], [4], [131], [3727]⟩⟩,
  ⟨11, [151, 305], [
      ⟨11, 2, true, [22], [227831, 1253070], [9], [25317, 139230], [1]⟩,
      ⟨11, 5, false, [4], [348080, 765765], [99], [3516, 7735], [1]⟩,
      ⟨11, 7, true, [22], [23833647, 37452870], [269], [88601, 139230], [1]⟩,
      ⟨11, 9, false, [1], [835383, 1021020], [44], [18986, 23205], [3]⟩,
      ⟨22, 3, false, [4], [20885, 153153], [99], [211, 1547], [10]⟩,
      ⟨22, 17, true, [118346, 153153], [28294378050, 73232351647, 47385538200], [7073624099, 18308126200, 11846384550], [4], [10]⟩,
      ⟨22, 21, true, [8], [11], [19], [1], [1262563, 1322685]⟩,
      ⟨33, 17, false, [17], [39781, 77220], [594], [67, 130], [7]⟩,
      ⟨77, 67, false, [3], [3109488, 3573570], [539], [5769, 6630], [2]⟩],
    ⟨0, 11, false, [1], [1451], [4], [363], [2111]⟩⟩,
  ⟨19, [], [
      ⟨19, 2, false, [2], [278462, 2645370], [19], [14656, 139230], [1]⟩,
      ⟨19, 3, false, [2], [208846, 1322685], [19], [10992, 69615], [2]⟩,
      ⟨19, 5, false, [4], [348076, 1322685], [19], [18320, 69615], [1]⟩,
      ⟨19, 6, false, [1], [1670764, 5290740], [19], [87935, 278460], [1]⟩,
      ⟨19, 7, true, [487306, 1322685], [249964920732, 1356950964915, 1841574325500], [124982704019, 678476143800, 920787162750], [2], [2]⟩,
      ⟨19, 11, false, [1], [1531532, 2645370], [19], [80607, 139230], [2]⟩,
      ⟨19, 12, false, [5], [668320, 1058148], [399], [1675, 2652], [1]⟩,
      ⟨19, 15, true, [19], [28358954, 35921340], [129], [219837, 278460], [1]⟩,
      ⟨19, 16, true, [19], [3282897, 3898440], [14], [234494, 278460], [1]⟩,
      ⟨38, 9, false, [4], [313268, 1322685], [19], [16488, 69615], [2]⟩,
      ⟨38, 13, true, [8], [171], [179], [1], [473667, 1384565]⟩,
      ⟨38, 17, false, [8], [591728, 1322685], [19], [31144, 69615], [1]⟩,
      ⟨133, 18, true, [147], [186637, 1379040], [104], [1796, 13260], [19]⟩,
      ⟨133, 67, false, [19], [981941, 1949220], [294], [3340, 6630], [1]⟩,
      ⟨209, 8, false, [3], [742574, 19399380], [209], [3553, 92820], [1]⟩,
      ⟨209, 52, true, [209], [170017819, 683340840], [2454], [69282, 278460], [1]⟩,
      ⟨209, 118, true, [209], [13992282, 24782940], [89], [157219, 278460], [1]⟩],
    ⟨0, 19, true, [1], [2131], [4], [533], [9931]⟩⟩]

private theorem stages5_valid : CoverValid (278460 * 5) 1 [0] stages5 := by
  decide

/-- Cover for the factor 5 when the other factor is coprime to 8778. -/
theorem normalForm_of_index_coprime_q5 {n : ℕ}
    (hp : (1 + (278460 * 5) * n).Prime) (hc : n.Coprime 8778) :
    NormalForm (1 + (278460 * 5) * n) :=
  cover_coprime stages5_valid hp hc

/-- Cover for the factor 5 and any prime second factor. -/
theorem normalForm_of_prime_index_q5 {n : ℕ}
    (hp : (1 + (278460 * 5) * n).Prime) (hn : n.Prime) :
    NormalForm (1 + (278460 * 5) * n) :=
  cover_prime stages5_valid hp hn

private def stages7 : List Stage := [
  ⟨2, [1], [], ⟨0, 2, false, [1], [883], [4], [221], [883]⟩⟩,
  ⟨3, [1, 5], [], ⟨0, 3, true, [1], [83], [4], [21], [56363]⟩⟩,
  ⟨5, [19, 29], [
      ⟨5, 2, true, [5], [2183127, 5457816], [14], [155938, 389844], [1]⟩,
      ⟨5, 3, true, [5], [2105158, 3508596], [9], [233907, 389844], [1]⟩,
      ⟨15, 1, false, [5], [77971, 1169532], [54], [1444, 21658], [1]⟩,
      ⟨15, 11, true, [857659, 1169532], [340544957286, 928757761568, 633243101400], [68109162989, 185751786220, 126648620280], [5], [1]⟩],
    ⟨0, 5, false, [1], [523], [4], [131], [3727]⟩⟩,
  ⟨11, [119], [
      ⟨11, 2, false, [4], [194927, 1072071], [99], [1969, 10829], [1]⟩,
      ⟨11, 3, true, [22], [478445, 1754298], [9], [53163, 194922], [1]⟩,
      ⟨11, 8, false, [1], [1039587, 1429428], [44], [23627, 32487], [3]⟩,
      ⟨22, 7, true, [11], [6253748, 19654635], [6253759, 19654635], [1], [248083, 779688]⟩,
      ⟨22, 15, true, [8], [11], [19], [1], [1262563, 1851759]⟩,
      ⟨22, 21, false, [8], [11], [19], [1], [93031, 97461]⟩,
      ⟨33, 29, false, [1], [1615085, 1837836], [594], [2719, 3094], [7]⟩,
      ⟨33, 31, false, [17], [101557, 108108], [594], [171, 182], [7]⟩,
      ⟨55, 34, false, [5], [883647, 1429428], [44], [20083, 32487], [3]⟩,
      ⟨55, 49, false, [1], [1273491, 1429428], [44], [28943, 32487], [15]⟩],
    ⟨0, 11, false, [1], [131], [4], [33], [32735]⟩⟩,
  ⟨19, [], [
      ⟨19, 3, false, [16], [73279, 464100], [14659, 92820], [5], [1]⟩,
      ⟨19, 7, false, [1], [2728912, 7407036], [19], [143627, 389844], [1]⟩,
      ⟨19, 8, true, [19], [21174686, 50289876], [129], [164145, 389844], [1]⟩,
      ⟨19, 9, false, [4], [877150, 1851759], [19], [46166, 97461], [1]⟩,
      ⟨19, 13, false, [2], [1266994, 1851759], [19], [66684, 97461], [2]⟩,
      ⟨19, 15, false, [2], [2923832, 3703518], [19], [153886, 194922], [1]⟩,
      ⟨19, 16, false, [1], [3118754, 3703518], [19], [164145, 194922], [2]⟩,
      ⟨38, 1, false, [4], [48731, 1851759], [19], [2565, 97461], [2]⟩,
      ⟨38, 23, false, [8], [1120802, 1851759], [19], [58990, 97461], [1]⟩,
      ⟨38, 37, false, [19], [108453, 111384], [104], [1043, 1071], [7]⟩,
      ⟨95, 14, false, [5], [1091564, 7407036], [19], [57451, 389844], [1]⟩,
      ⟨95, 24, false, [1], [1871252, 7407036], [19], [98487, 389844], [5]⟩,
      ⟨95, 49, false, [5], [1910236, 3703518], [19], [100539, 194922], [2]⟩,
      ⟨95, 59, true, [35], [3597117, 5791968], [104], [34588, 55692], [19]⟩,
      ⟨95, 69, false, [1], [2689924, 3703518], [19], [141575, 194922], [10]⟩,
      ⟨209, 86, true, [1463], [49705510, 120795948], [2169], [22917, 55692], [1]⟩,
      ⟨209, 196, false, [7], [5457819, 5819814], [209], [26114, 27846], [2]⟩],
    ⟨0, 19, false, [1], [11], [4], [3], [673367]⟩⟩]

private theorem stages7_valid : CoverValid (278460 * 7) 1 [0] stages7 := by
  decide

/-- Cover for the factor 7 when the other factor is coprime to 6270. -/
theorem normalForm_of_index_coprime_q7 {n : ℕ}
    (hp : (1 + (278460 * 7) * n).Prime) (hc : n.Coprime 6270) :
    NormalForm (1 + (278460 * 7) * n) :=
  cover_coprime stages7_valid hp hc

/-- Cover for the factor 7 and any prime second factor. -/
theorem normalForm_of_prime_index_q7 {n : ℕ}
    (hp : (1 + (278460 * 7) * n).Prime) (hn : n.Prime) :
    NormalForm (1 + (278460 * 7) * n) :=
  cover_prime stages7_valid hp hn

private def stages11 : List Stage := [
  ⟨2, [1], [], ⟨0, 2, true, [1], [211], [4], [53], [23227]⟩⟩,
  ⟨3, [1, 5], [], ⟨0, 3, true, [1], [79], [4], [20], [93055]⟩⟩,
  ⟨5, [13, 23], [
      ⟨5, 1, true, [5], [1102702, 5513508], [9], [122523, 612612], [1]⟩,
      ⟨5, 4, true, [5], [6861255, 8576568], [14], [490090, 612612], [1]⟩,
      ⟨15, 2, false, [5], [245047, 1837836], [54], [4538, 34034], [1]⟩,
      ⟨15, 7, true, [857659, 1837836], [340544957286, 1459476482464, 1563722760600], [68109162989, 291895664060, 312744552120], [5], [1]⟩],
    ⟨0, 5, false, [1], [1451], [4], [363], [2111]⟩⟩,
  ⟨7, [103, 173], [
      ⟨7, 3, true, [918923, 2144142], [172329587185, 804202508538, 938233656360], [86165253054, 402102326340, 469116828180], [2], [1]⟩,
      ⟨7, 6, false, [2], [1837841, 2144142], [49], [37507, 43758], [1]⟩,
      ⟨14, 9, false, [7], [112521, 175032], [104], [1082, 1683], [7]⟩,
      ⟨35, 8, false, [5], [980191, 4288284], [294], [3334, 14586], [1]⟩,
      ⟨35, 18, true, [2205415, 4288284], [413590934230, 1608404871216, 1563722760600], [82718627929, 321681831900, 312744552120], [5], [1]⟩],
    ⟨0, 7, false, [1], [131], [4], [33], [32735]⟩⟩,
  ⟨19, [], [
      ⟨19, 1, false, [1], [612616, 11639628], [19], [32243, 612612], [1]⟩,
      ⟨19, 4, false, [4], [612613, 2909907], [19], [32243, 153153], [1]⟩,
      ⟨19, 5, false, [1], [1531532, 5819814], [19], [80607, 306306], [2]⟩,
      ⟨19, 9, true, [19], [4062585, 8576568], [14], [290186, 612612], [1]⟩,
      ⟨19, 10, false, [2], [1531531, 2909907], [19], [80607, 153153], [2]⟩,
      ⟨19, 12, true, [19], [49911758, 79026948], [129], [386913, 612612], [1]⟩,
      ⟨19, 13, false, [2], [3981980, 5819814], [19], [209578, 306306], [1]⟩,
      ⟨19, 14, false, [16], [537379, 729300], [107479, 145860], [5], [1]⟩,
      ⟨19, 15, true, [2297296, 2909907], [5555333399142, 14073508061613, 8913219735420], [2777667848219, 7036755485760, 4456609867710], [2], [2]⟩,
      ⟨38, 11, false, [4], [842342, 2909907], [19], [44334, 153153], [2]⟩,
      ⟨38, 25, false, [8], [1914413, 2909907], [19], [100759, 153153], [1]⟩,
      ⟨95, 3, true, [35], [287421, 9101664], [104], [2764, 87516], [19]⟩,
      ⟨95, 18, false, [1], [1102702, 5819814], [19], [58037, 306306], [10]⟩,
      ⟨95, 78, false, [5], [9556748, 11639628], [19], [502987, 612612], [1]⟩,
      ⟨95, 83, false, [5], [5084680, 5819814], [19], [267615, 306306], [2]⟩,
      ⟨95, 93, false, [1], [11394584, 11639628], [19], [599715, 612612], [5]⟩,
      ⟨133, 103, false, [19], [3321005, 4288284], [294], [11296, 14586], [1]⟩],
    ⟨0, 19, false, [1], [269], [9], [30], [43270]⟩⟩]

private theorem stages11_valid : CoverValid (278460 * 11) 1 [0] stages11 := by
  decide

/-- Cover for the factor 11 when the other factor is coprime to 3990. -/
theorem normalForm_of_index_coprime_q11 {n : ℕ}
    (hp : (1 + (278460 * 11) * n).Prime) (hc : n.Coprime 3990) :
    NormalForm (1 + (278460 * 11) * n) :=
  cover_coprime stages11_valid hp hc

/-- Cover for the factor 11 and any prime second factor. -/
theorem normalForm_of_prime_index_q11 {n : ℕ}
    (hp : (1 + (278460 * 11) * n).Prime) (hn : n.Prime) :
    NormalForm (1 + (278460 * 11) * n) :=
  cover_prime stages11_valid hp hn

private def stages19 : List Stage := [
  ⟨2, [1], [], ⟨0, 2, false, [1], [71], [4], [18], [29807]⟩⟩,
  ⟨3, [1, 5], [], ⟨0, 3, false, [1], [10142], [9], [1127], [313]⟩⟩,
  ⟨5, [7, 17], [
      ⟨5, 1, true, [5], [2962815, 14814072], [14], [211630, 1058148], [1]⟩,
      ⟨5, 4, true, [5], [7618666, 9523332], [9], [846519, 1058148], [1]⟩,
      ⟨15, 8, true, [1693039, 3174444], [1327026573406, 4976346358256, 4665321624600], [265405653289, 995269906540, 933064324920], [5], [1]⟩,
      ⟨15, 13, false, [5], [2751187, 3174444], [54], [50948, 58786], [1]⟩],
    ⟨0, 5, true, [1], [2131], [4], [533], [9931]⟩⟩,
  ⟨7, [67, 137], [
      ⟨7, 1, true, [529079, 3703518], [57126937909, 799773276042, 2799192974760], [28563733494, 399888489780, 1399596487380], [2], [1]⟩,
      ⟨7, 2, false, [2], [1058153, 3703518], [49], [21595, 75582], [1]⟩,
      ⟨14, 3, false, [7], [64785, 302328], [104], [623, 2907], [7]⟩,
      ⟨35, 12, false, [5], [2539567, 7407036], [294], [8638, 25194], [1]⟩,
      ⟨35, 27, true, [5714011, 7407036], [2776348172734, 7197932249664, 4665321624600], [555270777349, 1439587931340, 933064324920], [5], [1]⟩],
    ⟨0, 7, false, [1], [11], [4], [3], [673367]⟩⟩,
  ⟨11, [1607], [
      ⟨11, 4, true, [22], [1731515, 4761666], [9], [192393, 529074], [1]⟩,
      ⟨11, 7, false, [1], [2469015, 3879876], [44], [56114, 88179], [3]⟩,
      ⟨11, 10, false, [4], [2645375, 2909907], [99], [26721, 29393], [1]⟩,
      ⟨22, 9, true, [8], [11], [19], [1], [2056174, 5026203]⟩,
      ⟨22, 17, false, [8], [11], [19], [1], [204415, 264537]⟩,
      ⟨33, 1, false, [17], [8893, 293436], [594], [15, 494], [7]⟩,
      ⟨55, 27, false, [5], [1904667, 3879876], [44], [43288, 88179], [3]⟩,
      ⟨55, 47, false, [1], [3315531, 3879876], [44], [75353, 88179], [15]⟩,
      ⟨77, 46, false, [3], [8112486, 13579566], [539], [15051, 25194], [2]⟩],
    ⟨0, 11, false, [1], [269], [9], [30], [43270]⟩⟩,
  ⟨23, [], [
      ⟨23, 1, true, [23], [414058, 9523332], [9], [46009, 1058148], [1]⟩,
      ⟨23, 2, false, [14], [151165, 1738386], [69], [2191, 25194], [1]⟩,
      ⟨23, 4, true, [1], [23], [4], [6], [736103, 4232592]⟩,
      ⟨23, 5, false, [2], [377911, 1738386], [69], [5477, 25194], [7]⟩,
      ⟨23, 6, false, [3], [1058158, 4056234], [299], [3539, 13566], [2]⟩,
      ⟨23, 8, true, [23], [16500975, 47440302], [269], [61342, 176358], [6]⟩,
      ⟨23, 10, false, [1], [10581494, 24337404], [69], [153355, 352716], [1]⟩,
      ⟨23, 11, false, [1], [23], [24], [1], [506071, 1058148]⟩,
      ⟨23, 12, false, [2], [6348895, 12168702], [69], [92013, 176358], [1]⟩,
      ⟨23, 13, true, [23], [5881156, 10405122], [59], [99681, 176358], [6]⟩,
      ⟨23, 14, false, [1], [2116298, 3476772], [69], [30671, 50388], [7]⟩,
      ⟨23, 15, true, [23], [33814730, 51849252], [49], [690097, 1058148], [1]⟩,
      ⟨23, 19, false, [7], [2872118, 3476772], [69], [41625, 50388], [1]⟩,
      ⟨23, 22, true, [23], [54655645, 57139992], [54], [1012142, 1058148], [1]⟩,
      ⟨115, 7, false, [10], [740705, 12168702], [69], [10735, 176358], [1]⟩,
      ⟨115, 62, false, [1], [6560519, 12168702], [69], [95080, 176358], [10]⟩,
      ⟨115, 67, false, [35], [2025598, 3476772], [69], [29357, 50388], [1]⟩,
      ⟨115, 72, false, [5], [15237334, 24337404], [69], [220831, 352716], [1]⟩,
      ⟨115, 87, true, [2630254, 3476772], [17546248359461, 46386630016428, 30657827818800], [501321456849, 1325332385520, 875937937680], [35], [1]⟩,
      ⟨253, 78, false, [1], [7503243, 24337404], [644], [11651, 37791], [11]⟩,
      ⟨253, 89, false, [11], [138], [149], [1], [62039, 176358]⟩],
    ⟨0, 23, false, [1], [89], [9], [10], [273454]⟩⟩]

private theorem stages19_valid : CoverValid (278460 * 19) 1 [0] stages19 := by
  decide

/-- Cover for the factor 19 when the other factor is coprime to 53130. -/
theorem normalForm_of_index_coprime_q19 {n : ℕ}
    (hp : (1 + (278460 * 19) * n).Prime) (hc : n.Coprime 53130) :
    NormalForm (1 + (278460 * 19) * n) :=
  cover_coprime stages19_valid hp hc

/-- Cover for the factor 19 and any prime second factor. -/
theorem normalForm_of_prime_index_q19 {n : ℕ}
    (hp : (1 + (278460 * 19) * n).Prime) (hn : n.Prime) :
    NormalForm (1 + (278460 * 19) * n) :=
  cover_prime stages19_valid hp hn

private theorem mem_small_factors {q : ℕ} (hq : q.Prime) (hd : q ∣ 43890) :
    q ∈ ([2, 3, 5, 7, 11, 19] : List ℕ) := by
  have h : q ∣ 2 * (3 * (5 * (7 * (11 * 19)))) := hd
  simp only [hq.dvd_mul] at h
  have eq_of_dvd {ell : ℕ} (hell : ell.Prime) (h : q ∣ ell) : q = ell :=
    ((Nat.dvd_prime hell).mp h).resolve_left hq.ne_one
  rcases h with h | h | h | h | h | h
  · simp [eq_of_dvd (by decide : Nat.Prime 2) h]
  · simp [eq_of_dvd (by decide : Nat.Prime 3) h]
  · simp [eq_of_dvd (by decide : Nat.Prime 5) h]
  · simp [eq_of_dvd (by decide : Nat.Prime 7) h]
  · simp [eq_of_dvd (by decide : Nat.Prime 11) h]
  · simp [eq_of_dvd (by decide : Nat.Prime 19) h]

private theorem normalForm_of_small_factor {q n : ℕ}
    (hq : q ∈ ([2, 3, 5, 7, 11, 19] : List ℕ)) (hn : n.Prime)
    (hp : (1 + 278460 * (q * n)).Prime) : NormalForm (1 + 278460 * (q * n)) := by
  rw [← Nat.mul_assoc] at hp ⊢
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact normalForm_of_prime_index_q2 hp hn
  · exact normalForm_of_prime_index_q3 hp hn
  · exact normalForm_of_prime_index_q5 hp hn
  · exact normalForm_of_prime_index_q7 hp hn
  · exact normalForm_of_prime_index_q11 hp hn
  · exact normalForm_of_prime_index_q19 hp hn

/-- Every prime in the residual progression with a semiprime index has a normal form. -/
theorem normalForm_of_semiprime_index {a b : ℕ} (ha : a.Prime) (hb : b.Prime)
    (hp : (1 + 278460 * (a * b)).Prime) : NormalForm (1 + 278460 * (a * b)) := by
  by_cases had : a ∣ 43890
  · exact normalForm_of_small_factor (mem_small_factors ha had) hb hp
  by_cases hbd : b ∣ 43890
  · rw [Nat.mul_comm a b] at hp ⊢
    exact normalForm_of_small_factor (mem_small_factors hb hbd) ha hp
  exact SierpinskiPrimeIndexCover.normalForm_of_index_coprime hp
    ((ha.coprime_iff_not_dvd.mpr had).mul_left (hb.coprime_iff_not_dvd.mpr hbd))

#print axioms normalForm_of_semiprime_index

end SierpinskiSemiprimeIndexCover
