import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! A quantitative midpoint gap for the ordered Type I denominator pair. -/

namespace SierpinskiMidpointGap

/-- If the ordered pair satisfies the Type I equation, the smaller denominator is
strictly below `2*p/5`, and the gap satisfies the quadratic inequality below. -/
theorem midpointGap {p x y j : ℤ}
    (hp : p % 5 = 1) (hj : j % 5 = 4)
    (hx : 0 < x) (hxy : x ≤ y) (hjpos : 0 < j)
    (he : 5 * j * x * y = (p * j + 1) * (x + y)) :
    5 * x < 2 * p ∧ 5 * p ≤ 9 * (2 * p - 5 * x) ^ 2 + 9 * (2 * p - 5 * x) + 1 := by
  let S := x + y
  let R := y - x
  let L := 5 * S - 4 * p
  let D := 2 * p - 5 * x
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  have hj4 : 4 ≤ j := by omega
  have hpj : 0 < p * j + 1 := by
    have hprod : 0 < 5 * j * x * y := by positivity
    rw [he] at hprod
    exact pos_of_mul_pos_left hprod (by omega)
  have horder : 5 * j * x ≤ 2 * (p * j + 1) := by
    apply le_of_mul_le_mul_right _ hy
    rw [he]
    calc
      _ ≤ (p * j + 1) * (2 * y) := mul_le_mul_of_nonneg_left (by omega) hpj.le
      _ = _ := by ring
  have hround : 5 * x < 2 * p := by
    by_contra! h
    have hdiff : 3 ≤ 5 * x - 2 * p := by omega
    have hprod := mul_le_mul_of_nonneg_left hdiff hjpos.le
    nlinarith only [horder, hj4, hprod]
  have hD : 0 ≤ D := by dsimp [D]; omega

  have hR : 5 * j * R ^ 2 = S * (j * L - 4) := by
    dsimp [S, R, L]
    linear_combination -4 * he
  have hfactor : 0 ≤ j * L - 4 := by
    apply nonneg_of_mul_nonneg_left _ (show 0 < S by dsimp [S]; omega)
    rw [mul_comm, ← hR]
    positivity
  have hL : 1 ≤ L := by
    by_contra! h
    have := mul_nonpos_of_nonneg_of_nonpos hjpos.le (show L ≤ 0 by omega)
    omega
  have hLmod : L % 5 = 1 := by dsimp [L, S]; omega
  have hstrict : 0 < j * L - 4 := by
    by_contra! h
    have hzero : j * L - 4 = 0 := by omega
    have hle : j ≤ j * L := by
      simpa using mul_le_mul_of_nonneg_left hL hjpos.le
    have hj_eq : j = 4 := by omega
    have hL_eq : L = 1 := by rw [hj_eq] at hzero; omega
    have hRzero : R = 0 := by
      rw [hzero, mul_zero] at hR
      rcases mul_eq_zero.mp hR with h | h
      · omega
      · simpa using h
    have hy_eq : y = x := by dsimp [R] at hRzero; omega
    dsimp [L, S] at hL_eq
    omega

  have hgap : p * (j * L - 4) = j * D ^ 2 + j * D * L + L := by
    dsimp [D, L, S]
    linear_combination 5 * he
  refine ⟨hround, ?_⟩
  change 5 * p ≤ 9 * D ^ 2 + 9 * D + 1
  by_cases hL_eq : L = 1
  · rw [hL_eq, mul_one, mul_one] at hgap
    have hj9 : 9 ≤ j := by rw [hL_eq, mul_one] at hstrict; omega
    have hprod : 0 ≤ (j - 9) * (4 * D ^ 2 + 4 * D + 1) :=
      mul_nonneg (by omega) (by positivity)
    apply le_of_mul_le_mul_right _ (show 0 < j - 4 by omega)
    nlinarith only [hprod, hgap]
  · have hL6 : 6 ≤ L := by omega
    have hjL : 24 ≤ j * L := by
      simpa using mul_le_mul hj4 hL6 (by omega : 0 ≤ (6 : ℤ)) hjpos.le
    have hsq : 0 ≤ (j * (L - 5) - 4) * D ^ 2 := by
      apply mul_nonneg _ (sq_nonneg D)
      have hle : j ≤ j * (L - 5) := by
        simpa using mul_le_mul_of_nonneg_left (show 1 ≤ L - 5 by omega) hjpos.le
      omega
    have hlin : 0 ≤ (j * L - 24) * D := mul_nonneg (by omega) hD
    have hconst : 0 ≤ (2 * j - 5) * L - 8 := by
      have hle : 18 ≤ (2 * j - 5) * L := by
        simpa using mul_le_mul (show 3 ≤ 2 * j - 5 by omega) hL6
          (by omega : 0 ≤ (6 : ℤ)) (by omega : 0 ≤ 2 * j - 5)
      omega
    have hbound : 5 * p ≤ D ^ 2 + 6 * D + 2 := by
      apply le_of_mul_le_mul_right _ hstrict
      nlinarith only [hsq, hlin, hconst, hgap]
    have hDpos : 1 ≤ D := by dsimp [D]; omega
    nlinarith only [hbound, hDpos, sq_nonneg D]

/-- The ordered Type I parameters give both gap bounds for the smaller
denominator `w * h * r`. The two parameter equations are the Type I
alternative in `SierpinskiPrimeNormalForm.decomposition_of_normalForm`. -/
theorem midpointGap_of_typeI {p w h r s k : ℕ}
    (hp : p % 5 = 1) (hw : 0 < w) (hh : 0 < h) (hr : 0 < r) (hrs : r ≤ s)
    (hprod : 5 * w * r * s = p * k + 1) (hsum : r + s = k * h) :
    5 * (w * h * r) < 2 * p ∧
      5 * p ≤ 9 * (2 * p - 5 * (w * h * r)) ^ 2 + 9 * (2 * p - 5 * (w * h * r)) + 1 := by
  have hk : 0 < k := by
    by_contra! hzero
    have : k = 0 := by omega
    simp [this] at hsum
    omega
  have hkmod : k % 5 = 4 := by
    have hmod : (p * k + 1) % 5 = 0 := by
      rw [← hprod, show 5 * w * r * s = (w * r * s) * 5 by ring, Nat.mul_mod]
      simp
    rw [Nat.add_mod, Nat.mul_mod p k, hp] at hmod
    simp only [one_mul, Nat.mod_mod] at hmod
    omega
  have he : 5 * k * (w * h * r) * (w * h * s) =
      (p * k + 1) * (w * h * r + w * h * s) := by
    calc
      _ = (5 * w * r * s) * (w * h * (k * h)) := by ring
      _ = (p * k + 1) * (w * h * (r + s)) := by rw [hprod, ← hsum]
      _ = _ := by ring
  have hgap := midpointGap (p := (p : ℤ)) (x := (↑(w * h * r) : ℤ))
    (y := (↑(w * h * s) : ℤ)) (j := (k : ℤ))
    (by exact_mod_cast hp) (by exact_mod_cast hkmod)
    (by exact_mod_cast (show 0 < w * h * r by positivity))
    (by exact_mod_cast Nat.mul_le_mul_left (w * h) hrs)
    (by exact_mod_cast hk) (by exact_mod_cast he)
  have hsmall : 5 * (w * h * r) < 2 * p := by exact_mod_cast hgap.1
  refine ⟨hsmall, ?_⟩
  zify [hsmall.le]
  simpa using hgap.2

end SierpinskiMidpointGap
