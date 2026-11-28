import SierpinskiFixedDenominator

/-! A parent H2 prime for which the second fixed-denominator test is essential. -/

namespace SierpinskiPivotExample

/-- Check a block of 2^depth candidate divisors with logarithmic evaluation depth. -/
private def clearBlock (n start : ℕ) : ℕ → Bool
  | 0 => n % start != 0
  | i + 1 => clearBlock n start i && clearBlock n (start + 2 ^ i) i

private theorem join_blocks {n start i : ℕ} (hl : clearBlock n start i = true)
    (hr : clearBlock n (start + 2 ^ i) i = true) : clearBlock n start (i + 1) = true :=
  Bool.and_eq_true_iff.mpr ⟨hl, hr⟩

private theorem clearBlock_sound {n start m depth : ℕ} (hb : clearBlock n start depth = true)
    (hlo : start ≤ m) (hhi : m < start + 2 ^ depth) : ¬ m ∣ n := by
  induction depth generalizing start with
  | zero =>
    have he : m = start := by simp only [Nat.pow_zero] at hhi; omega
    subst m
    intro hd
    simp [clearBlock, Nat.mod_eq_zero_of_dvd hd] at hb
  | succ i ih =>
    obtain ⟨l, r⟩ := Bool.and_eq_true_iff.mp hb
    rw [Nat.pow_succ] at hhi
    by_cases hl : m < start + 2 ^ i
    · exact ih l hlo hl
    · exact ih r (by omega) (by omega)

private theorem prime_of_clear {n depth : ℕ} (hn : 1 < n)
    (hb : clearBlock n 2 depth = true) (hsq : n.sqrt < 2 + 2 ^ depth) : n.Prime := by
  rw [Nat.prime_def_le_sqrt]
  exact ⟨hn, fun m hm hmn => clearBlock_sound hb hm (by omega)⟩

open SierpinskiFixedDenominator

private def products (k : ℕ) : List ℕ → List ℕ
  | [] => [1 % k]
  | q :: qs =>
    let rest := products k qs
    rest ++ rest.map (fun v => (q % k * v) % k)

private theorem mem_products_of_dvd {k d : ℕ} {xs : List ℕ}
    (hq : ∀ q ∈ xs, q.Prime) (hd : d ∣ xs.prod) : d % k ∈ products k xs := by
  induction xs generalizing d with
  | nil =>
    have hh : d = 1 := Nat.dvd_one.mp hd
    simp [products, hh]
  | cons q xs ih =>
    obtain ⟨a, b, ha, hb, heq⟩ := Nat.dvd_mul.mp (show d ∣ q * xs.prod from hd)
    have hmem := ih (fun u hu => hq u (List.mem_cons_of_mem q hu)) hb
    rcases (Nat.dvd_prime (hq _ List.mem_cons_self)).mp ha with rfl | rfl
    · apply List.mem_append_left
      simpa [← heq] using hmem
    · apply List.mem_append_right
      exact List.mem_map.mpr ⟨b % k, hmem, by rw [← heq]; exact (Nat.mul_mod a b k).symm⟩

theorem parent_h2_conditions :
    Nat.Prime 35642881 ∧ 35642881 % 180 = 1 ∧ 18001 < 35642881 ∧
    ¬ Nat.Prime ((35642881 + 4) / 5) ∧
    (∀ d, d ∣ (35642881 + 4) / 5 → d % 4 ≠ 3) := by
  refine ⟨prime_of_clear (depth := 13) (by decide) (by
    iterate 7 (all_goals apply join_blocks)
    all_goals decide +kernel) (Nat.sqrt_lt.mpr (by decide)), by decide, by decide, ?_, ?_⟩
  · intro h
    have hf := (Nat.dvd_prime h).mp (by decide : 29 ∣ (35642881 + 4) / 5)
    omega
  · intro d hd
    let qs : List ℕ := [29, 401, 613]
    have hqs : ∀ q ∈ qs, q.Prime := by
      intro q hq
      simp [qs] at hq
      rcases hq with rfl | rfl | rfl <;> decide +kernel
    have hde : d ∣ qs.prod := (show qs.prod = (35642881 + 4) / 5 by decide) ▸ hd
    have hres := mem_products_of_dvd (k := 4) hqs hde
    have hout : 3 ∉ products 4 qs := by decide +kernel
    exact fun he => hout (he ▸ hres)

/-- No divisor gives the first congruence, even though the literal pivot works. -/
theorem first_target_excluded : ¬ HasDivisor 29 (7128582 ^ 2) 7128582 := by
  rintro ⟨d, hd, hsum⟩
  let qs : List ℕ := [2, 2, 3, 3, 61, 61, 19477, 19477]
  have hqs : ∀ q ∈ qs, q.Prime := by
    intro q hq
    simp [qs] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · decide
    · decide
    · decide
    · exact prime_of_clear (depth := 8) (by decide) (by decide +kernel) (Nat.sqrt_lt.mpr (by decide))
  have hde : d ∣ qs.prod := (show qs.prod = 7128582 ^ 2 by decide) ▸ hd
  have hres := mem_products_of_dvd (k := 29) hqs hde
  have hout : ((29 - 7128582 % 29) % 29) ∉ products 29 qs := by decide +kernel
  exact hout ((show d % 29 = (29 - 7128582 % 29) % 29 by omega) ▸ hres)

theorem second_target : 33489 ∣ 7128582 ^ 2 ∧ 29 ∣ 5 * 33489 + 1 := by decide +kernel

/-- The second test for p gives 5/p=1/M+1/y+1/z at these explicit denominators. -/
theorem decomposition :
    5 * 7128582 * 8761541977202 * 1467075202721018499 =
    35642881 * (7128582 * 8761541977202 + 7128582 * 1467075202721018499 +
      8761541977202 * 1467075202721018499) := by decide +kernel

#print axioms parent_h2_conditions
#print axioms first_target_excluded
#print axioms decomposition

end SierpinskiPivotExample
