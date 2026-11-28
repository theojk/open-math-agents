import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Agy's polynomial propagation on a fixed norm line, with a positive family
on the progression `p % 278460 = 1`. -/

namespace SierpinskiNormPropagation

/-- The seed norm is `N = 5 * m * k^2 * delta + M`. The update preserves it.
The cleared identity only needs `m` and `k` to be nonzero. -/
theorem propagate (M m k s0 delta p0 c1 c2 z : ℤ)
    (hm : m ≠ 0) (hk : k ≠ 0)
    (hline : M * p0 = 5 * s0 ^ 2 + delta)
    (hprod : 5 * m * k ^ 2 * p0 + 1 = (5 * m * k * c1 - 1) * (5 * m * k * c2 - 1)) :
    let P0 := 5 * m * k * c1 - 1
    let Q0 := 5 * m * k * c2 - 1
    let Y0 := 5 * k * s0
    let S := m * Q0 + M * P0 - 2 * m * Y0
    let dz := 5 * m * k * M * S * z ^ 2 + (m * Q0 - M * P0) * z
    let s := s0 + M * dz
    let beta := 5 * m * k * M * S * z ^ 2 + 2 * (m * Y0 - M * P0) * z + c1
    let gamma := 5 * k * M ^ 2 * S * z ^ 2 + 2 * M * (Q0 - Y0) * z + c2
    M * (5 * m * k * beta * gamma - beta - gamma) = k * (5 * s ^ 2 + delta) := by
  intro P0 Q0 Y0 S dz s beta gamma
  let N := 5 * m * k ^ 2 * delta + M
  have hseed : M * P0 * Q0 - m * Y0 ^ 2 = N := by
    change 5 * m * k ^ 2 * p0 + 1 = P0 * Q0 at hprod
    dsimp only [Y0, N]
    linear_combination -(M * hprod) + (5 * m * k ^ 2) * hline
  have hupdate :
      M * (5 * m * k * beta - 1) * (5 * m * k * gamma - 1) - m * (5 * k * s) ^ 2 =
        M * P0 * Q0 - m * Y0 ^ 2 := by
    -- The coordinates m*Q, M*P and m*Y receive the same quadratic increment.
    dsimp only [beta, gamma, s, dz, S, P0, Q0, Y0]
    ring
  have hnorm := hupdate.trans hseed
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (by decide : (5 : ℤ) ≠ 0) hm) hk)
  dsimp only [N] at hnorm
  linear_combination hnorm

def x (z : ℤ) : ℤ := 15070 * z ^ 2 + 1089 * z - 18

def beta (z : ℤ) : ℤ := 15070 * z ^ 2 - 418 * z + 3

def gamma (z : ℤ) : ℤ := 7535 * z ^ 2 + 1298 * z + 56

def p (z : ℤ) : ℤ := 5 * x z ^ 2 + 1

theorem beta_pos (z : ℤ) : 0 < beta z := by
  have h : 0 < 60280 * beta z := by
    unfold beta
    nlinarith only [sq_nonneg (30140 * z - 418)]
  linarith only [h]

theorem gamma_pos (z : ℤ) : 0 < gamma z := by
  have h : 0 < 30140 * gamma z := by
    unfold gamma
    nlinarith only [sq_nonneg (15070 * z + 1298)]
  linarith only [h]

/-- The seed has `S = 1507`, giving a quadratic update. -/
theorem p_eq (z : ℤ) : p z = 10 * beta z * gamma z - beta z - gamma z := by
  have h := propagate 1 2 1 (-18) 1 1621 3 56 z
    (by decide) (by decide) (by decide) (by decide)
  dsimp only [p, x, beta, gamma]
  linear_combination -h

/-- Three positive integer denominators for `5 / p z`, with the equation cleared. -/
theorem cleared_triple (z : ℤ) :
    let C := 2 * beta z * gamma z
    let D := 2 * p z * beta z
    let E := 2 * p z * gamma z
    0 < C ∧ 0 < D ∧ 0 < E ∧ 5 * C * D * E = p z * (D * E + C * E + C * D) := by
  dsimp only
  have hp : 0 < p z := by
    unfold p
    linarith only [sq_nonneg (x z)]
  have hb := beta_pos z
  have hg := gamma_pos z
  have htwo : (0 : ℤ) < 2 := by decide
  refine ⟨mul_pos (mul_pos htwo hb) hg, mul_pos (mul_pos htwo hp) hb,
    mul_pos (mul_pos htwo hp) hg, ?_⟩
  linear_combination -(4 * p z ^ 2 * beta z * gamma z) * p_eq z

theorem progression (w : ℤ) : p (-54 + 9282 * w) % 278460 = 1 := by
  let q := 15070 * 9282 * w ^ 2 + (1089 - 2 * 15070 * 54) * w + 4728
  have hx : x (-54 + 9282 * w) = 9282 * q := by
    dsimp only [x, q]
    ring
  have hp : p (-54 + 9282 * w) = 278460 * (1547 * q ^ 2) + 1 := by
    rw [p, hx]
    ring
  rw [hp]
  omega

#print axioms propagate
#print axioms beta_pos
#print axioms gamma_pos
#print axioms p_eq
#print axioms cleared_triple
#print axioms progression

end SierpinskiNormPropagation
