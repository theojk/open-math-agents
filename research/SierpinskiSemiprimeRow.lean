import SierpinskiFiveCofactor

/-! Polynomial row soundness shared by the semiprime-index and factor-pair covers. -/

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
      ring1

private theorem eval_scale (u a : ℕ) (bs : List ℕ) :
    eval u (bs.map (a * ·)) = a * eval u bs := by
  induction bs with
  | nil => simp [eval]
  | cons b bs ih =>
    simp only [List.map_cons, eval, ih]
    ring1

private theorem eval_mul (u : ℕ) (as bs : List ℕ) :
    eval u (polyMul as bs) = eval u as * eval u bs := by
  induction as with
  | nil => simp [polyMul, eval]
  | cons a as ih =>
    simp only [polyMul, eval_add, eval_scale, eval, ih, zero_add]
    ring1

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
    ring1

/-- Positive leading values and polynomial identities for a normal-form row. -/
def Row.Valid (B : ℕ) (row : Row) : Prop :=
  0 < row.r.headD 0 ∧ 0 < row.s.headD 0 ∧ 0 < row.k.headD 0 ∧
    polyAdd row.r row.s = polyMul row.k row.h ∧
    (if row.typeI then polyAdd (polyMul (row.parameter B) row.k) [1]
      else polyAdd (row.parameter B) row.k) =
    polyMul (polyMul (polyMul [5] row.r) row.s) row.w

instance (B : ℕ) (row : Row) : Decidable (row.Valid B) := by
  unfold Row.Valid
  infer_instance

/-- A valid row gives a normal form at every index in its progression. -/
theorem Row.sound {B : ℕ} {row : Row} (h : row.Valid B) (u : ℕ) :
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

/-- The row applies whenever the index has its stated residue. -/
theorem Row.sound_of_mod {B n : ℕ} {row : Row} (h : row.Valid B)
    (hn : n % row.period = row.residue) : NormalForm (1 + B * n) := by
  have hindex := Nat.mod_add_div n row.period
  rw [hn] at hindex
  rw [← hindex]
  exact Row.sound h (n / row.period)

end SierpinskiSemiprimeIndexCover
