import Mathlib.Tactic.Ring

/-! Bounds for the affine profile at the residue 21 modulo `5 * e`. -/

namespace SierpinskiAffineProfileBound

/-- The two exact quotients are positive and satisfy the affine balance. -/
theorem affine_profile {m e c f k : ℕ} (he : 0 < e) (hce : c ∣ e)
    (hprod : f * k = 5 * e * c * m + 1)
    (hf : 5 * e ∣ f + 21) (hk : 5 * e ∣ 21 * k + 1) :
    let A := (f + 21) / (5 * e)
    let B := (21 * k + 1) / (5 * e)
    0 < A ∧ 0 < B ∧ 5 * e * A * B = 21 * c * m + A + 21 * B ∧ c ∣ A + 21 * B := by
  intro A B
  have hfA : 5 * e * A = f + 21 := Nat.mul_div_cancel' hf
  have hkB : 5 * e * B = 21 * k + 1 := Nat.mul_div_cancel' hk
  have hA : 0 < A := Nat.pos_of_ne_zero (by
    intro h
    rw [h, Nat.mul_zero] at hfA
    omega)
  have hB : 0 < B := Nat.pos_of_ne_zero (by
    intro h
    rw [h, Nat.mul_zero] at hkB
    omega)
  have hbal : 5 * e * A * B = 21 * c * m + A + 21 * B := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 5 * e by omega)
    suffices (5 * e) * (5 * e * A * B) + 21 = (5 * e) * (21 * c * m + A + 21 * B) + 21
      from Nat.add_right_cancel this
    calc
      _ = (5 * e * A) * (5 * e * B) + 21 := by ring
      _ = 21 * (f * k) + (f + 21) + 21 * (21 * k + 1) := by rw [hfA, hkB]; ring
      _ = _ := by rw [hprod, ← hfA, ← hkB]; ring
  have hleft : c ∣ 5 * e * A * B :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hce 5) A) B
  have hterm : c ∣ 21 * c * m := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_refl c) 21) m
  rw [hbal, Nat.add_assoc] at hleft
  exact ⟨hA, hB, hbal, (Nat.dvd_add_iff_right hterm).mpr hleft⟩

private theorem profile_sum_le {A B : ℕ} (hA : 0 < A) (hB : 0 < B) :
    A + 21 * B ≤ 22 * (A * B) := by
  have h₁ : A ≤ A * B := by simpa using Nat.mul_le_mul_left A hB
  have h₂ : B ≤ A * B := by simpa using Nat.mul_le_mul_right B hA
  omega

/-- For `e ≥ 25`, the product of the two quotients and the cofactor `c`
are both bounded in terms of `m`. -/
theorem affine_profile_bound {m e c f k : ℕ} (he : 25 ≤ e) (hce : c ∣ e) (hcle : c ≤ e)
    (hprod : f * k = 5 * e * c * m + 1)
    (hf : 5 * e ∣ f + 21) (hk : 5 * e ∣ 21 * k + 1) :
    let A := (f + 21) / (5 * e)
    let B := (21 * k + 1) / (5 * e)
    5 * e * A * B = 21 * c * m + A + 21 * B ∧ c ∣ A + 21 * B ∧
      4 * (A * B) ≤ 21 * m ∧ c ≤ 116 * m := by
  intro A B
  obtain ⟨hA, hB, hbal, hdvd⟩ :
      0 < A ∧ 0 < B ∧ 5 * e * A * B = 21 * c * m + A + 21 * B ∧ c ∣ A + 21 * B :=
    affine_profile (by omega : 0 < e) hce hprod hf hk
  have hsum := profile_sum_le hA hB
  have hsum_e := hsum.trans (Nat.mul_le_mul_right (A * B) (show 22 ≤ e by omega))
  have hscaled : e * (4 * (A * B)) ≤ 21 * c * m := by
    rw [show e * (4 * (A * B)) = 4 * (e * (A * B)) by ring]
    rw [show 5 * e * A * B = 5 * (e * (A * B)) by ring] at hbal
    omega
  have hab : 4 * (A * B) ≤ 21 * m := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < e)
    calc
      _ ≤ 21 * c * m := hscaled
      _ ≤ 21 * e * m := Nat.mul_le_mul_right m (Nat.mul_le_mul_left 21 hcle)
      _ = e * (21 * m) := by ring
  have hc := (Nat.le_of_dvd (show 0 < A + 21 * B by omega) hdvd).trans hsum
  exact ⟨hbal, hdvd, hab, by omega⟩

/-- At `e = 5` the congruences and product already contradict `c ∣ 5`. -/
theorem no_solution_m_one_e_five {c f k : ℕ} (hce : c ∣ 5)
    (hprod : f * k = 25 * c + 1) (hf : 25 ∣ f + 21) (hk : 25 ∣ 21 * k + 1) : False := by
  have hc := Nat.le_of_dvd (by decide : 0 < 5) hce
  have hk19 : 19 ≤ k := by omega
  have hle := Nat.mul_le_mul_left f hk19
  rw [hprod] at hle
  have hf4 : f = 4 := by omega
  rw [hf4] at hprod
  have hk19' : k = 19 := by omega
  have hc3 : c = 3 := by omega
  subst c
  exact (by decide : ¬ 3 ∣ 5) hce

private theorem profile_sum_le_one_add {A B : ℕ} (hA : 0 < A) (hB : 0 < B) :
    A + 21 * B ≤ 21 * (A * B) + 1 := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hA)
  have ha : a ≤ a * B := by simpa using Nat.mul_le_mul_left a hB
  rw [Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul]
  omega

-- The indices range over `e ∈ {25, 125}`, `c ∈ {1, 5, 25}`, and `1 ≤ A, B ≤ 5`.
private theorem small_profiles_impossible :
    ∀ (i : Fin 2) (j : Fin 3) (a b : Fin 5),
      5 * (25 * 5 ^ i.val) * (a.val + 1) * (b.val + 1) ≠
        21 * 5 ^ j.val + (a.val + 1) + 21 * (b.val + 1) := by decide

/-- At `m = 1`, the affine profile has no solution for powers of five
`e, c` with `e ≥ 5`. -/
theorem no_solution_m_one_powers_of_five {e c f k : ℕ} (he : 5 ≤ e) (hce : c ∣ e)
    (hepow : ∃ i : ℕ, e = 5 ^ i) (hcpow : ∃ j : ℕ, c = 5 ^ j)
    (hprod : f * k = 5 * e * c + 1) (hf : 5 * e ∣ f + 21) (hk : 5 * e ∣ 21 * k + 1) :
    False := by
  rcases hepow with ⟨i, hi⟩
  rcases hcpow with ⟨j, hj⟩
  by_cases hi2 : 2 ≤ i
  · have he25 : 25 ≤ e := hi ▸ Nat.pow_le_pow_right (by decide : 0 < 5) hi2
    have hprod' : f * k = 5 * e * c * 1 + 1 := by simpa using hprod
    let A := (f + 21) / (5 * e)
    let B := (21 * k + 1) / (5 * e)
    obtain ⟨hA, hB, hbal, hdvd⟩ :
        0 < A ∧ 0 < B ∧ 5 * e * A * B = 21 * c + A + 21 * B ∧ c ∣ A + 21 * B := by
      simpa only [Nat.mul_one] using affine_profile (by omega : 0 < e) hce hprod' hf hk
    have hbound := (affine_profile_bound he25 hce (Nat.le_of_dvd (by omega) hce) hprod' hf hk).2.2.1
    change 4 * (A * B) ≤ 21 * 1 at hbound
    have hab : A * B ≤ 5 := by omega
    have hca := Nat.le_of_dvd (show 0 < A + 21 * B by omega) hdvd
    have hc106 : c ≤ 106 := by
      have := profile_sum_le_one_add hA hB
      omega
    have he126 : e ≤ 126 := by
      have hsum := profile_sum_le hA hB
      -- The balance and `c ≤ A + 21 * B` give `5 * e ≤ 22 * 22`.
      have hscaled : (5 * e) * (A * B) ≤ (22 * 22) * (A * B) := by
        rw [← Nat.mul_assoc, hbal]
        omega
      rw [Nat.mul_comm (5 * e), Nat.mul_comm (22 * 22)] at hscaled
      have := Nat.le_of_mul_le_mul_left hscaled (Nat.mul_pos hA hB)
      omega
    have hi4 : i < 4 := by
      by_contra h
      have hbig : 625 ≤ 5 ^ i := Nat.pow_le_pow_right (by decide : 0 < 5) (by omega : 4 ≤ i)
      omega
    have hj3 : j < 3 := by
      by_contra h
      have hbig : 125 ≤ 5 ^ j := Nat.pow_le_pow_right (by decide : 0 < 5) (by omega : 3 ≤ j)
      omega
    have hA5 : A ≤ 5 := (by simpa using Nat.mul_le_mul_left A hB : A ≤ A * B).trans hab
    have hB5 : B ≤ 5 := (by simpa using Nat.mul_le_mul_right B hA : B ≤ A * B).trans hab
    have he_repr : 25 * 5 ^ (i - 2) = e := by
      rw [hi]
      change 5 ^ 2 * 5 ^ (i - 2) = 5 ^ i
      rw [← pow_add, show 2 + (i - 2) = i by omega]
    have hcheck := small_profiles_impossible ⟨i - 2, by omega⟩ ⟨j, hj3⟩
      ⟨A - 1, by omega⟩ ⟨B - 1, by omega⟩
    change 5 * (25 * 5 ^ (i - 2)) * (A - 1 + 1) * (B - 1 + 1) ≠
      21 * 5 ^ j + (A - 1 + 1) + 21 * (B - 1 + 1) at hcheck
    rw [he_repr, ← hj, show A - 1 + 1 = A by omega, show B - 1 + 1 = B by omega] at hcheck
    exact hcheck hbal
  · have he5 : e = 5 := by
      have hsmall : 5 ^ i ≤ 5 := Nat.pow_le_pow_right (by decide : 0 < 5) (by omega : i ≤ 1)
      omega
    rw [he5] at hce hprod hf hk
    exact no_solution_m_one_e_five hce hprod hf hk

#print axioms affine_profile
#print axioms affine_profile_bound
#print axioms no_solution_m_one_e_five
#print axioms small_profiles_impossible
#print axioms no_solution_m_one_powers_of_five

end SierpinskiAffineProfileBound
