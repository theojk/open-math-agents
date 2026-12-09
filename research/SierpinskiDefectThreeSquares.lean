import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Zify

/-! The defect `3 * s ^ 2` is impossible for primes congruent to `1` modulo `15`.

This formalizes the defect-three argument recorded in `SierpinskiDefectSquareClasses.md`
in commit `f394899`. It uses Jacobi symbols as in `SierpinskiNormParity`.
-/

namespace SierpinskiDefectThreeSquares

/-- For odd denominators, reciprocity identifies the character of `-15` with
the product of the characters modulo `3` and modulo `5`. -/
private theorem jacobiSym_neg_fifteen {q : ℕ} (hq : Odd q) :
    jacobiSym (-15) q = jacobiSym (q : ℤ) 15 := by
  have h15 : Odd (15 : ℕ) := by decide
  have hsign : qrSign q 15 = jacobiSym (-1) q := by
    rw [qrSign.symm hq h15, qrSign,
      ZMod.χ₄_nat_three_mod_four (by decide : 15 % 4 = 3)]
  have hrecip : jacobiSym 15 q = qrSign q 15 * jacobiSym (q : ℤ) 15 := by
    simpa only [Nat.cast_ofNat] using jacobiSym.quadratic_reciprocity' h15 hq
  calc
    jacobiSym (-15) q = jacobiSym (-1) q * jacobiSym 15 q := by
      simpa using jacobiSym.mul_left (-1) 15 q
    _ = jacobiSym (q : ℤ) 15 := by
      rw [hrecip, hsign, ← mul_assoc, ← pow_two,
        jacobiSym.sq_one (by simp), one_mul]

private theorem jacobiSym_fifteen_eq_one_iff (n : ℕ) :
    jacobiSym (n : ℤ) 15 = 1 ↔
      n % 15 = 1 ∨ n % 15 = 2 ∨ n % 15 = 4 ∨ n % 15 = 8 := by
  have hmod : jacobiSym (n : ℤ) 15 = jacobiSym ((n % 15 : ℕ) : ℤ) 15 := by
    simpa only [Int.natCast_mod, Nat.cast_ofNat] using jacobiSym.mod_left (n : ℤ) 15
  rw [hmod]
  have hr : n % 15 < 15 := Nat.mod_lt _ (by decide)
  generalize n % 15 = r at *
  interval_cases r <;> norm_num

private theorem jacobiSym_eq_one_of_prime_dvd_norm {p s q : ℕ}
    (hp : p.Prime) (hp15 : p % 15 = 1) (hq : q.Prime)
    (hd : q ∣ p ^ 2 + 15 * s ^ 2) : jacobiSym (q : ℤ) 15 = 1 := by
  rcases hq.eq_two_or_odd' with rfl | hodd
  · norm_num
  by_cases hqp : q = p
  · subst q
    exact (jacobiSym_fifteen_eq_one_iff p).mpr (Or.inl hp15)
  have : Fact q.Prime := ⟨hq⟩
  have hp0 : (p : ZMod q) ≠ 0 := by
    intro h
    rcases (Nat.dvd_prime hp).mp ((ZMod.natCast_eq_zero_iff p q).mp h) with hq1 | hqp'
    · exact hq.ne_one hq1
    · exact hqp hqp'
  have hnorm : (p : ZMod q) ^ 2 - ((-15 : ℤ) : ZMod q) * (s : ZMod q) ^ 2 = 0 := by
    have h := (ZMod.natCast_eq_zero_iff (p ^ 2 + 15 * s ^ 2) q).mpr hd
    push_cast at h ⊢
    simpa only [neg_mul, sub_neg_eq_add] using h
  have h15 : ((-15 : ℤ) : ZMod q) ≠ 0 := by
    intro h
    rw [h, zero_mul, sub_zero] at hnorm
    exact hp0 (sq_eq_zero_iff.mp hnorm)
  rw [← jacobiSym_neg_fifteen hodd, ← jacobiSym.legendreSym.to_jacobiSym]
  exact legendreSym.eq_one_of_sq_sub_mul_sq_eq_zero' h15 hp0 hnorm

/-- Every divisor of the norm lies in the subgroup `{1, 2, 4, 8}` modulo `15`. -/
theorem dvd_norm_mod_fifteen {p s d : ℕ} (hp : p.Prime) (hp15 : p % 15 = 1)
    (hd : d ∣ p ^ 2 + 15 * s ^ 2) :
    d % 15 = 1 ∨ d % 15 = 2 ∨ d % 15 = 4 ∨ d % 15 = 8 := by
  apply (jacobiSym_fifteen_eq_one_iff d).mp
  induction d using induction_on_primes with
  | zero =>
    have hpos := pow_pos hp.pos 2
    simp at hd
    omega
  | one => norm_num
  | prime_mul q a hq ih =>
    rw [Nat.cast_mul, jacobiSym.mul_left,
      jacobiSym_eq_one_of_prime_dvd_norm hp hp15 hq ((dvd_mul_right q a).trans hd),
      ih ((dvd_mul_left a q).trans hd), one_mul]

/-- The defect-three square class cannot satisfy the balance and product equations. -/
theorem no_defect_three_square {p s X Y Z : ℕ} (hp : p.Prime) (hp15 : p % 15 = 1)
    (hs : 0 < s) (hbalance : 5 * X * Y = p * (X + Y) + 3 * s ^ 2)
    (hprod : 3 * s ^ 2 * Z = p * X * Y) : False := by
  have h3 : Nat.Prime 3 := by decide
  have hp3 : ¬ 3 ∣ p := by omega
  have hs3 : 3 ∣ 3 * s ^ 2 := dvd_mul_right 3 (s ^ 2)
  have hXY3 : 3 ∣ X * Y := by
    have hdiv : 3 ∣ p * (X * Y) := by
      rw [← mul_assoc, ← hprod]
      exact dvd_mul_of_dvd_left hs3 Z
    exact (h3.dvd_mul.mp hdiv).resolve_left hp3
  have hsum3 : 3 ∣ X + Y := by
    have hdiv : 3 ∣ 5 * X * Y := by
      rw [mul_assoc]
      exact dvd_mul_of_dvd_right hXY3 5
    rw [hbalance] at hdiv
    exact (h3.dvd_mul.mp ((Nat.dvd_add_iff_left hs3).mpr hdiv)).resolve_left hp3
  have hthree : 3 ∣ X ∧ 3 ∣ Y := by
    rcases h3.dvd_mul.mp hXY3 with hX | hY <;> omega
  have head_pos {A B : ℕ} (h : 5 * A * B = p * (A + B) + 3 * s ^ 2) : p < 5 * A := by
    by_contra! hle
    have hmul := Nat.mul_le_mul_right B hle
    have hscale : 0 < 3 * s ^ 2 := by positivity
    rw [Nat.mul_add] at h
    omega
  have hX := head_pos hbalance
  have hY := head_pos (by
    simpa only [mul_assoc, mul_comm X Y, add_comm X Y] using hbalance :
      5 * Y * X = p * (Y + X) + 3 * s ^ 2)
  have hnorm : (5 * X - p) * (5 * Y - p) = p ^ 2 + 15 * s ^ 2 := by
    zify [hX.le, hY.le] at hbalance ⊢
    linear_combination 5 * hbalance
  have hg15 : (5 * X - p) % 15 = 14 := by omega
  have hd : 5 * X - p ∣ p ^ 2 + 15 * s ^ 2 := ⟨5 * Y - p, hnorm.symm⟩
  have hallowed := dvd_norm_mod_fifteen hp hp15 hd
  omega

#print axioms dvd_norm_mod_fifteen
#print axioms no_defect_three_square

end SierpinskiDefectThreeSquares
