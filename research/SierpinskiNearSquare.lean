import FormalConjectures.Wikipedia.SierpinskiEgyptianFractionConjecture
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace SierpinskiNearSquare

open SierpinskiEgyptianFractionConjecture (HasSierpinskiDecomposition)

private theorem certificate (p a m w c t : ℤ) :
    5 * w * ((a - m) * t + 1) * ((a + m) * t + 1) -
        p * ((5 * a - c) * t + 5) - (5 * m - c) * (5 * m + c) =
      (w * t - 5 * a + c) * (5 * (a ^ 2 - m ^ 2) * t + 5 * a + c) +
        (5 * (a ^ 2 - m ^ 2) + w - p) * ((5 * a - c) * t + 5) := by
  ring

/-- The two signed factors give the cross-multiplied near-square identity.
The algebra only needs the equations and the bounds on `c`. -/
theorem near_square_identity {p a m w t r s : ℕ} {c : ℤ}
    (hc_lower : -(5 * (m : ℤ)) < c) (hc_upper : c < 5 * (m : ℤ))
    (hp : (p : ℤ) = 5 * ((a : ℤ) ^ 2 - (m : ℤ) ^ 2) + w)
    (ht : (w : ℤ) * t = 5 * (a : ℤ) - c)
    (hr : (5 * (m : ℤ) - c) * r = ((a : ℤ) - m) * t + 1)
    (hs : (5 * (m : ℤ) + c) * s = ((a : ℤ) + m) * t + 1) :
    10 * m * w * r * s = p * (r + s) + 2 * m := by
  let U : ℤ := 5 * (m : ℤ) - c
  let V : ℤ := 5 * (m : ℤ) + c
  let M : ℤ := ((a : ℤ) - m) * t + 1
  let N : ℤ := ((a : ℤ) + m) * t + 1
  let K : ℤ := (5 * (a : ℤ) - c) * t + 5
  change U * (r : ℤ) = M at hr
  change V * (s : ℤ) = N at hs
  have hU : 0 < U := sub_pos.mpr hc_upper
  have hV : 0 < V := by dsimp [V]; omega
  have ht_zero : (w : ℤ) * t - 5 * (a : ℤ) + c = 0 := by rw [ht]; ring
  have hp_zero : 5 * ((a : ℤ) ^ 2 - (m : ℤ) ^ 2) + w - p = 0 :=
    sub_eq_zero.mpr hp.symm
  have hcert := certificate p a m w c t
  rw [ht_zero, hp_zero, zero_mul, zero_mul, add_zero] at hcert
  change 5 * (w : ℤ) * M * N - p * K - U * V = 0 at hcert
  have hprod : 5 * (w : ℤ) * M * N = p * K + U * V := by omega
  have hsum : V * M + U * N = 2 * (m : ℤ) * K := by
    dsimp [U, V, M, N, K]
    ring
  have hid : 10 * (m : ℤ) * w * r * s = p * ((r : ℤ) + s) + 2 * m := by
    apply mul_left_cancel₀ (mul_ne_zero hU.ne' hV.ne')
    calc
      _ = (2 * (m : ℤ)) * (5 * (w : ℤ) * (U * r) * (V * s)) := by ring
      _ = (2 * (m : ℤ)) * (p * K + U * V) := by rw [hr, hs, hprod]
      _ = (p : ℤ) * (2 * (m : ℤ) * K) + 2 * (m : ℤ) * (U * V) := by ring
      _ = (p : ℤ) * (V * (U * r) + U * (V * s)) + 2 * (m : ℤ) * (U * V) := by
        rw [← hsum, ← hr, ← hs]
      _ = _ := by ring
  exact_mod_cast hid

/-- The unit-fraction denominators are `p * w * r * s`, `2 * m * w * r`,
and `2 * m * w * s`. -/
theorem decomposition_of_near_square {p a m w t r s : ℕ} {c : ℤ}
    (hp : 0 < p) (hm : 0 < m) (hw : 0 < w) (hr : 0 < r) (hs : 0 < s)
    (hc_lower : -(5 * (m : ℤ)) < c) (hc_upper : c < 5 * (m : ℤ))
    (hp_eq : (p : ℤ) = 5 * ((a : ℤ) ^ 2 - (m : ℤ) ^ 2) + w)
    (ht_eq : (w : ℤ) * t = 5 * (a : ℤ) - c)
    (hr_eq : (5 * (m : ℤ) - c) * r = ((a : ℤ) - m) * t + 1)
    (hs_eq : (5 * (m : ℤ) + c) * s = ((a : ℤ) + m) * t + 1) :
    HasSierpinskiDecomposition p := by
  have hid := near_square_identity hc_lower hc_upper hp_eq ht_eq hr_eq hs_eq
  have hq : 10 * (m : ℚ) * w * r * s = p * ((r : ℚ) + s) + 2 * m := by
    exact_mod_cast hid
  refine ⟨p * w * r * s, 2 * m * w * r, 2 * m * w * s,
    Nat.succ_le_of_lt (by positivity), Nat.succ_le_of_lt (by positivity),
    Nat.succ_le_of_lt (by positivity), ?_⟩
  push_cast
  calc
    _ = (10 * (m : ℚ) * w * r * s) / (2 * (m : ℚ) * p * w * r * s) := by
      field_simp <;> ring
    _ = ((p : ℚ) * ((r : ℚ) + s) + 2 * m) / (2 * (m : ℚ) * p * w * r * s) := by
      rw [hq]
    _ = _ := by field_simp <;> ring

/-- The H2 example has cofactor `397 * 39394788877`, strictly between
`3954710 ^ 2` and `3954711 ^ 2`. -/
theorem example_cofactor_nonsquare : ∀ x : ℕ, (78198655920841 + 4) / 5 ≠ x ^ 2 := by
  intro x hx
  have hlo : 3954710 ^ 2 < x ^ 2 := by rw [← hx]; norm_num
  have hhi : x ^ 2 < 3954711 ^ 2 := by rw [← hx]; norm_num
  have hgt : 3954710 < x := by
    by_contra! h
    exact (not_le_of_gt hlo) (Nat.pow_le_pow_left h 2)
  have hlt : x < 3954711 := by
    by_contra! h
    exact (not_le_of_gt hhi) (Nat.pow_le_pow_left h 2)
  omega

/-- A worked decomposition for the nonsquare H2 example using `c = -4`. -/
theorem example_decomposition : HasSierpinskiDecomposition 78198655920841 := by
  apply decomposition_of_near_square (a := 3954710) (m := 1) (w := 346) (c := -4)
    (t := 57149) (r := 25111962738) (s := 226007778940) <;> norm_num

#print axioms near_square_identity
#print axioms decomposition_of_near_square
#print axioms example_cofactor_nonsquare
#print axioms example_decomposition

end SierpinskiNearSquare
