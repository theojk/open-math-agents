import Lean.Elab.Tactic.Omega
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The Type II parametrization and its square factor in natural-number arithmetic. -/

namespace SierpinskiDualCore

/-- Type II gives the displayed denominators and square factor. If `p * k` is squarefree,
it is the squarefree part of `p * X * Y * Z`. -/
theorem explicit_decomposition {k a b c g p : ℕ}
    (hk : 0 < k) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hp : 0 < p)
    (hgap : 5 * k * a * b = p + g) (hsum : g * c = a + b) :
    let X := k * a * b
    let Y := p * k * a * c
    let Z := p * k * b * c
    0 < X ∧ 0 < Y ∧ 0 < Z ∧
      5 * X * Y * Z = p * (X * Y + X * Z + Y * Z) ∧
      p * X * Y * Z = (p * k) * (p * k * a * b * c) ^ 2 := by
  intro X Y Z
  refine ⟨by dsimp only [X]; positivity, by dsimp only [Y]; positivity,
    by dsimp only [Z]; positivity, ?_, ?_⟩
  · calc
      _ = (p ^ 2 * k ^ 2 * a * b * c) * ((5 * k * a * b) * c) := by
        dsimp only [X, Y, Z]
        ring
      _ = (p ^ 2 * k ^ 2 * a * b * c) * (p * c + (a + b)) := by
        rw [hgap, Nat.add_mul, hsum]
      _ = _ := by
        dsimp only [X, Y, Z]
        ring
  · dsimp only [X, Y, Z]
    ring

/-- The two divisibilities and coprimality give exact positive quotients for `b` and `c`. -/
theorem parameters_of_divisors {k a g p : ℕ}
    (hk : 0 < k) (ha : 0 < a) (hg : 0 < g) (hp : 0 < p)
    (hcore : g ∣ p + 5 * k * a ^ 2) (hgap : 5 * k * a ∣ p + g)
    (hcop : Nat.Coprime g (5 * k * a)) :
    let b := (p + g) / (5 * k * a)
    let c := (a + b) / g
    0 < b ∧ 0 < c ∧ 5 * k * a * b = p + g ∧ g * c = a + b := by
  intro b c
  have hb : 5 * k * a * b = p + g := Nat.mul_div_cancel' hgap
  have hbpos : 0 < b := Nat.div_pos (Nat.le_of_dvd (by positivity) hgap) (by positivity)
  have hd : g ∣ a + b := by
    apply hcop.dvd_of_dvd_mul_left
    rw [show (5 * k * a) * (a + b) = p + 5 * k * a ^ 2 + g by
      rw [Nat.mul_add, hb]
      ring]
    exact dvd_add hcore (dvd_refl g)
  have hcpos : 0 < c := Nat.div_pos (Nat.le_of_dvd (by positivity) hd) hg
  exact ⟨hbpos, hcpos, hb, Nat.mul_div_cancel' hd⟩

/-- At least one of `a`, `c`, and `g` has cube at most `2 * a * b`. -/
theorem min_cube_le_two_mul {a b c g : ℕ} (hab : a ≤ b) (hsum : c * g = a + b) :
    (min a (min c g)) ^ 3 ≤ 2 * a * b := by
  let m := min a (min c g)
  have hmcg : m ≤ min c g := min_le_right _ _
  calc
    m ^ 3 = m * (m * m) := by ring
    _ ≤ a * (c * g) := Nat.mul_le_mul (min_le_left _ _)
      (Nat.mul_le_mul (hmcg.trans (min_le_left _ _)) (hmcg.trans (min_le_right _ _)))
    _ = a * (a + b) := by rw [hsum]
    _ ≤ a * (2 * b) := Nat.mul_le_mul_left a (by omega)
    _ = 2 * a * b := by ring

/-- If `X = k * a * b` is at most `3 * p / 5`, the least parameter has cube at most `3 * p`. -/
theorem min_cube_le_three_mul {k a b c g p : ℕ} (hk : 0 < k)
    (hab : a ≤ b) (hsum : c * g = a + b) (hX : 5 * (k * a * b) ≤ 3 * p) :
    (min a (min c g)) ^ 3 ≤ 3 * p := by
  calc
    _ ≤ 2 * a * b := min_cube_le_two_mul hab hsum
    _ = 2 * (a * b) := by ring
    _ ≤ (5 * k) * (a * b) := Nat.mul_le_mul_right _ (by omega)
    _ = 5 * (k * a * b) := by ring
    _ ≤ 3 * p := hX

#print axioms explicit_decomposition
#print axioms parameters_of_divisors
#print axioms min_cube_le_two_mul
#print axioms min_cube_le_three_mul

end SierpinskiDualCore
