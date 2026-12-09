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

/-- For `p ≡ 1 (mod 15)`, a positive decomposition of `5 / p` rules out
`p * X * Y * Z` being three times a square. -/
theorem no_product_three_square {p X Y Z : ℕ} (hp : p.Prime) (hp15 : p % 15 = 1)
    (hX : 0 < X) (hY : 0 < Y) (hZ : 0 < Z)
    (hdecomp : 5 * X * Y * Z = p * (X * Y + X * Z + Y * Z)) :
    ¬ ∃ w : ℕ, p * X * Y * Z = 3 * w ^ 2 := by
  rintro ⟨w, hw⟩
  let t := 5 * X * Y - p * (X + Y)
  have hsum : 5 * X * Y * Z = p * (X + Y) * Z + p * X * Y := by
    rw [hdecomp]
    ring
  have htZ : t * Z = p * X * Y := by
    dsimp [t]
    rw [Nat.sub_mul, hsum, Nat.add_sub_cancel_left]
  have ht : 0 < t := Nat.pos_of_mul_pos_right (htZ.symm ▸ Nat.mul_pos (Nat.mul_pos hp.pos hX) hY)
  have hbalance : 5 * X * Y = p * (X + Y) + t :=
    (Nat.add_sub_of_le (Nat.lt_of_sub_pos ht).le).symm
  have htsq : t * Z ^ 2 = 3 * w ^ 2 := by
    rw [pow_two Z, ← mul_assoc, htZ, hw]
  have hsq : (3 * w) ^ 2 = 3 * t * Z ^ 2 := by
    calc
      (3 * w) ^ 2 = 3 * (3 * w ^ 2) := by ring
      _ = 3 * t * Z ^ 2 := by rw [← htsq, mul_assoc]
  obtain ⟨u, hu⟩ := (Nat.pow_dvd_pow_iff two_ne_zero).mp
    ⟨3 * t, hsq.trans (mul_comm _ _)⟩
  have husq : u ^ 2 = 3 * t := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hZ 2)
    rw [hu, mul_pow] at hsq
    exact hsq.trans (mul_comm _ _)
  have h3 : Nat.Prime 3 := by decide
  have hu3 : 3 ∣ u := h3.dvd_of_dvd_pow ⟨t, husq⟩
  have hts : t = 3 * (u / 3) ^ 2 := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3)
    calc
      3 * t = u ^ 2 := husq.symm
      _ = (3 * (u / 3)) ^ 2 := congrArg (· ^ 2) (Nat.mul_div_cancel' hu3).symm
      _ = 3 * (3 * (u / 3) ^ 2) := by ring
  rw [hts] at ht hbalance htZ
  have hs : 0 < u / 3 := by
    by_contra! hs
    simp [Nat.eq_zero_of_le_zero hs] at ht
  exact no_defect_three_square hp hp15 hs hbalance htZ

#print axioms dvd_norm_mod_fifteen
#print axioms no_defect_three_square
#print axioms no_product_three_square

end SierpinskiDefectThreeSquares
