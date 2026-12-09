import SierpinskiCenteredDivisor
import SierpinskiFixedDenominator

/-! A single divisor test for the first denominator `(p + 29) / 5`
when `p + 29 = 30 * W`. -/

namespace SierpinskiPivot29SingleTarget

private def divisors36 : List ℕ := [1, 2, 3, 4, 6, 9, 12, 18, 36]

private theorem mem_divisors36 {d : ℕ} (hd : d ∣ 36) : d ∈ divisors36 := by
  have h : ∀ n : Fin 37, n.val ∣ 36 → n.val ∈ divisors36 := by decide +kernel
  exact h ⟨d, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)⟩ hd

private theorem dvd_of_mem_divisors36 {d : ℕ} (hd : d ∈ divisors36) : d ∣ 36 :=
  (by decide +kernel : ∀ n ∈ divisors36, n ∣ 36) d hd

private def centeredHit (A B : Fin 29) : Bool :=
  divisors36.any fun e => decide ((6 * B.val + e * A.val) % 29 = 0)

private def singleHit (A B : Fin 29) : Bool :=
  divisors36.any fun f => (List.finRange 3).any fun i => (List.finRange 3).any fun j =>
    decide ((5 * (f * A.val ^ i.val * B.val ^ j.val) + 1) % 29 = 0)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem residue_table : ∀ A B : Fin 29,
    A.val ≠ 0 → B.val ≠ 0 → centeredHit A B = true → singleHit A B = true := by
  decide +kernel

private theorem prime29 : Nat.Prime 29 := by decide

private theorem self_residue (n : ℕ) : n ≡ n % 29 [MOD 29] := by
  simp [Nat.ModEq]

/-- At `M = 6 * W`, a divisor meeting the centered target yields a divisor
meeting the single target modulo 29. -/
theorem first_target_implies_single_target {W : ℕ} (hW : 0 < W) (hcop : Nat.Coprime 29 W) :
    (∃ d : ℕ, d ∣ (6 * W) ^ 2 ∧ 29 ∣ 6 * W + d) →
      ∃ d : ℕ, d ∣ (6 * W) ^ 2 ∧ 29 ∣ 5 * d + 1 := by
  rintro ⟨d, hd, hsum⟩
  rw [Nat.mul_pow, show 6 ^ 2 = 36 by decide] at hd
  obtain ⟨e, D, he, hD, hd_eq⟩ := Nat.dvd_mul.mp hd
  obtain ⟨c, a, b, hw, _, hD_eq⟩ :=
    SierpinskiCenteredDivisor.witness_of_divisor (k := 1) hW (Nat.coprime_one_left W)
      hD (one_dvd _)
  have hca : c * a ∣ W := ⟨b, hw.factorization⟩
  have ha : a ∣ W := (Nat.dvd_mul_left a c).trans hca
  have hb : b ∣ W := ⟨c * a, hw.factorization.trans (Nat.mul_comm _ _)⟩
  have hlinear : 29 ∣ 6 * b + e * a := by
    apply (hcop.coprime_dvd_right hca).dvd_of_dvd_mul_left
    rw [show (c * a) * (6 * b + e * a) = 6 * W + d by
      rw [hw.factorization, ← hd_eq, hD_eq]
      ring1]
    exact hsum
  let A : Fin 29 := ⟨a % 29, Nat.mod_lt _ (by decide)⟩
  let B : Fin 29 := ⟨b % 29, Nat.mod_lt _ (by decide)⟩
  have hA : A.val ≠ 0 := fun h =>
    (prime29.coprime_iff_not_dvd.mp (hcop.coprime_dvd_right ha)) (Nat.dvd_of_mod_eq_zero h)
  have hB : B.val ≠ 0 := fun h =>
    (prime29.coprime_iff_not_dvd.mp (hcop.coprime_dvd_right hb)) (Nat.dvd_of_mod_eq_zero h)
  have hlinear_res : (6 * b + e * a) % 29 = (6 * B.val + e * A.val) % 29 :=
    ((self_residue b).mul_left 6).add ((self_residue a).mul_left e)
  have hcentered : centeredHit A B = true := List.any_eq_true.mpr
    ⟨e, mem_divisors36 he, decide_eq_true
      (hlinear_res.symm.trans (Nat.mod_eq_zero_of_dvd hlinear))⟩
  have hsingle := residue_table A B hA hB hcentered
  unfold singleHit at hsingle
  obtain ⟨f, hf, hi⟩ := List.any_eq_true.mp hsingle
  obtain ⟨i, _, hj⟩ := List.any_eq_true.mp hi
  obtain ⟨j, _, htarget⟩ := List.any_eq_true.mp hj
  refine ⟨f * a ^ i.val * b ^ j.val, ?_, ?_⟩
  · rw [Nat.mul_assoc f, Nat.mul_pow, show 6 ^ 2 = 36 by decide, hw.factorization]
    apply Nat.mul_dvd_mul (dvd_of_mem_divisors36 hf)
    rw [Nat.mul_pow, Nat.mul_pow]
    have hab : a ^ i.val * b ^ j.val ∣ a ^ 2 * b ^ 2 :=
      Nat.mul_dvd_mul (pow_dvd_pow a (Nat.le_of_lt_succ i.isLt))
        (pow_dvd_pow b (Nat.le_of_lt_succ j.isLt))
    simpa only [Nat.mul_assoc] using Nat.dvd_mul_left_of_dvd hab (c ^ 2)
  · apply Nat.dvd_of_mod_eq_zero
    have hab := (((self_residue a).pow i.val).mul_left f).mul ((self_residue b).pow j.val)
    have hmod : (5 * (f * a ^ i.val * b ^ j.val) + 1) % 29 =
        (5 * (f * A.val ^ i.val * B.val ^ j.val) + 1) % 29 :=
      (hab.mul_left 5).add_right 1
    exact hmod.trans (of_decide_eq_true htarget)

/-- For prime `p` with `p + 29 = 30 * W`, the first denominator `6 * W`
works exactly when the single divisor target modulo 29 is attained. -/
theorem fixed_denominator_iff_single_target {p W : ℕ} (hp : p.Prime) (he : p + 29 = 30 * W) :
    let M := 6 * W
    (∃ y z : ℕ, 0 < y ∧ 0 < z ∧ 5 * M * y * z = p * (M * y + M * z + y * z)) ↔
      ∃ d : ℕ, d ∣ M ^ 2 ∧ 29 ∣ 5 * d + 1 := by
  dsimp only
  have hW : 0 < W := by omega
  have hp29 : p ≠ 29 := by omega
  have hcp : Nat.Coprime 29 p := (Nat.coprime_primes prime29 hp).mpr hp29.symm
  have hcop : Nat.Coprime 29 W := prime29.coprime_iff_not_dvd.mpr (by
    intro hd
    have hsum : 29 ∣ p + 29 := by rw [he]; exact Nat.dvd_mul_left_of_dvd hd 30
    exact (prime29.coprime_iff_not_dvd.mp hcp) ((Nat.dvd_add_iff_left (dvd_refl 29)).mpr hsum))
  have hcm : Nat.Coprime 29 (6 * W) := (by decide : Nat.Coprime 29 6).mul_right hcop
  have hpiv : 5 * (6 * W) = p + 29 := by omega
  rw [SierpinskiFixedDenominator.fixed_denominator_iff_offsets hp (by decide : 0 < 29)
    (Nat.mul_pos (by decide) hW) hcp hcm hpiv]
  constructor
  · rintro ⟨d, hd, hfirst | hsecond⟩
    · exact first_target_implies_single_target hW hcop ⟨d, hd, hfirst⟩
    · exact ⟨d, hd, hsecond⟩
  · rintro ⟨d, hd, hsecond⟩
    exact ⟨d, hd, Or.inr hsecond⟩

#print axioms first_target_implies_single_target
#print axioms fixed_denominator_iff_single_target

end SierpinskiPivot29SingleTarget
