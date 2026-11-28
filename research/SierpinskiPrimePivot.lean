import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.Nat
import Mathlib.Tactic.Ring

/-! Replace a prime first denominator by a composite one in the residual class. -/

namespace SierpinskiPrimePivot

private theorem dvd_iff_of_modEq {a b k : ℕ} (h : a ≡ b [MOD k]) :
    k ∣ a ↔ k ∣ b := by
  rw [← Nat.modEq_zero_iff_dvd, ← Nat.modEq_zero_iff_dvd]
  exact ⟨fun ha => h.symm.trans ha, fun hb => h.trans hb⟩

/-- The two fixed-denominator divisor targets of `SierpinskiFixedDenominator`
reduce to three divisibilities when the denominator is prime. -/
theorem prime_targets_iff {p M : ℕ} (hp : p.Prime) (hM : M.Prime)
    (hp5 : p % 5 = 1) (hlo : p < 5 * M) (hhi : 5 * M ≤ 3 * p) :
    let k := 5 * M - p
    (∃ d : ℕ, d ∣ M ^ 2 ∧ (k ∣ M + d ∨ k ∣ 5 * d + 1)) ↔
      k ∣ p + 5 ∨ k ∣ p + 1 ∨ k ∣ p ^ 2 + 5 := by
  dsimp only
  let k := 5 * M - p
  change (∃ d : ℕ, d ∣ M ^ 2 ∧ (k ∣ M + d ∨ k ∣ 5 * d + 1)) ↔
    k ∣ p + 5 ∨ k ∣ p + 1 ∨ k ∣ p ^ 2 + 5
  have hk : 5 * M = p + k := by omega
  have hk5 : k % 5 = 4 := by omega
  have hk5cop : k.Coprime 5 :=
    (Nat.prime_five.coprime_iff_not_dvd.mpr (by omega)).symm
  have hMcop : k.Coprime M := by
    apply (hM.coprime_iff_not_dvd.mpr ?_).symm
    intro hMk
    have hMp : M ∣ p := by
      apply (Nat.dvd_add_iff_left hMk).mpr
      rw [← hk]
      exact dvd_mul_left M 5
    rcases (Nat.dvd_prime hp).mp hMp with h | h
    · exact hM.ne_one h
    · omega
  have hmod : 5 * M ≡ p [MOD k] := by
    rw [hk, Nat.add_modulus_modEq_iff]
  have hsum : k ∣ M + 1 ↔ k ∣ p + 5 := by
    rw [← hk5cop.dvd_mul_left (n := M + 1), Nat.mul_add, Nat.mul_one]
    exact dvd_iff_of_modEq (hmod.add (Nat.ModEq.refl 5))
  have hlin : k ∣ 5 * M + 1 ↔ k ∣ p + 1 :=
    dvd_iff_of_modEq (hmod.add (Nat.ModEq.refl 1))
  have hquad : k ∣ 5 * M ^ 2 + 1 ↔ k ∣ p ^ 2 + 5 := by
    rw [← hk5cop.dvd_mul_left (n := 5 * M ^ 2 + 1)]
    rw [show 5 * (5 * M ^ 2 + 1) = (5 * M) ^ 2 + 5 by ring]
    exact dvd_iff_of_modEq ((hmod.pow 2).add (Nat.ModEq.refl 5))
  constructor
  · rintro ⟨d, hd, ht⟩
    obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow hM).mp hd
    have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi' with rfl | rfl | rfl
    · simp only [pow_zero, Nat.mul_one] at ht
      rcases ht with hs | hs
      · exact Or.inl (hsum.mp hs)
      · have hle : k ≤ 6 := Nat.le_of_dvd (by decide) hs
        have h4 : k = 4 := by omega
        exact ((by decide : ¬ 4 ∣ 6) (h4 ▸ hs)).elim
    · simp only [pow_one] at ht
      rcases ht with hs | hs
      · rw [← Nat.two_mul] at hs
        have hk2 : k ∣ 2 := hMcop.dvd_mul_right.mp hs
        have := Nat.le_of_dvd (by decide : 0 < 2) hk2
        omega
      · exact Or.inr (Or.inl (hlin.mp hs))
    · rcases ht with hs | hs
      · rw [show M + M ^ 2 = M * (M + 1) by ring] at hs
        exact Or.inl (hsum.mp (hMcop.dvd_mul_left.mp hs))
      · exact Or.inr (Or.inr (hquad.mp hs))
  · rintro (hs | hs | hs)
    · exact ⟨1, one_dvd _, Or.inl (hsum.mpr hs)⟩
    · refine ⟨M, ?_, Or.inr (hlin.mpr hs)⟩
      rw [pow_two]
      exact dvd_mul_right M M
    · exact ⟨M ^ 2, dvd_refl _, Or.inr (hquad.mpr hs)⟩

private theorem not_dvd_six_mul {k Q : ℕ} (hk5 : k % 5 = 4) (hQ : 0 < Q)
    (hDiv : ∀ t : ℕ, 0 < t → t ∣ Q → t % 5 = 1) :
    ¬ k ∣ 6 * Q := by
  intro hk
  obtain ⟨a, b, ha, hb, hab⟩ := exists_dvd_and_dvd_of_dvd_mul hk
  have ha5 : a % 5 ≠ 4 := by
    intro h
    have hle : a ≤ 6 := Nat.le_of_dvd (by decide) ha
    have ha4 : a = 4 := by omega
    exact (by decide : ¬ 4 ∣ 6) (ha4 ▸ ha)
  have hb5 := hDiv b (Nat.pos_of_dvd_of_pos hb hQ) hb
  apply ha5
  rwa [hab, Nat.mul_mod, hb5, Nat.mul_one, Nat.mod_mod] at hk5

private theorem composite_of_dvd_add_one {p k : ℕ}
    (hp4 : p % 4 = 1) (hp5 : p % 5 = 1) (hk5 : k % 5 = 4) (hd : k ∣ p + 1) :
    ∃ N e : ℕ, 1 < N ∧ ¬ N.Prime ∧ p < 5 * N ∧ 5 * N ≤ p + (p + 1) / 9 + 1 ∧
      e ∣ N ^ 2 ∧ (5 * N - p) ∣ N + e := by
  obtain ⟨s, hs⟩ := hd
  let w := (k + 1) / 5
  have hw : 5 * w = k + 1 := by omega
  have hw' : 1 < w := by
    by_contra! h
    have hk4 : k = 4 := by omega
    rw [hk4] at hs
    omega
  have hs' : 1 < s := by
    by_contra! h
    have : s = 0 ∨ s = 1 := by omega
    rcases this with rfl | rfl
    · simp at hs
    · simp only [Nat.mul_one] at hs
      omega
  have hsle : s ≤ (p + 1) / 9 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 9)).mpr
    rw [hs, mul_comm s 9]
    exact Nat.mul_le_mul_right s (by omega)
  have hN : 5 * (w * s) = p + s + 1 := by
    rw [← Nat.mul_assoc, hw, Nat.add_mul, ← hs, Nat.one_mul]
    omega
  refine ⟨w * s, w, ?_, ?_, by omega, by omega, ?_, ?_⟩
  · have h := Nat.mul_le_mul_right s (show 1 ≤ w by omega)
    simp only [Nat.one_mul] at h
    omega
  · simp [Nat.prime_mul_iff, ne_of_gt hw', ne_of_gt hs']
  · exact dvd_trans (dvd_mul_right w s) (by rw [pow_two]; exact dvd_mul_right _ _)
  · rw [show 5 * (w * s) - p = s + 1 by omega, ← Nat.mul_add_one]
    exact dvd_mul_left _ _

/-- Under the two divisor-residue hypotheses, the composite replacement comes
from a divisor of `p + 1` at least nine. -/
theorem small_composite_pivot_of_prime {p M d : ℕ} (hpmod : p % 278460 = 1)
    (hlinear : ∀ t : ℕ, 0 < t → t ∣ (p + 5) / 6 → t % 5 = 1)
    (hquadratic : ∀ t : ℕ, 0 < t → t ∣ (p ^ 2 + 5) / 6 → t % 5 = 1)
    (hp : p.Prime) (hM : M.Prime)
    (hlo : p < 5 * M) (hhi : 5 * M ≤ 3 * p)
    (hd : d ∣ M ^ 2) (ht : (5 * M - p) ∣ M + d ∨ (5 * M - p) ∣ 5 * d + 1) :
    ∃ N e : ℕ, 1 < N ∧ ¬ N.Prime ∧ p < 5 * N ∧ 5 * N ≤ p + (p + 1) / 9 + 1 ∧
      e ∣ N ^ 2 ∧ (5 * N - p) ∣ N + e := by
  have hp4 : p % 4 = 1 := by omega
  have hp5 : p % 5 = 1 := by omega
  have hp6 : p % 6 = 1 := by omega
  have hpSq : p ^ 2 % 6 = 1 := by rw [pow_two, Nat.mul_mod, hp6]
  have hpSqPos : 0 < p ^ 2 := Nat.pow_pos hp.pos
  let k := 5 * M - p
  have hk5 : k % 5 = 4 := by omega
  have htargets : k ∣ p + 5 ∨ k ∣ p + 1 ∨ k ∣ p ^ 2 + 5 :=
    (prime_targets_iff hp hM hp5 hlo hhi).mp ⟨d, hd, ht⟩
  rcases htargets with h | h | h
  · rw [show p + 5 = 6 * ((p + 5) / 6) by omega] at h
    exact (not_dvd_six_mul hk5 (by omega) hlinear h).elim
  · exact composite_of_dvd_add_one hp4 hp5 hk5 h
  · rw [show p ^ 2 + 5 = 6 * ((p ^ 2 + 5) / 6) by omega] at h
    exact (not_dvd_six_mul hk5 (by omega) hquadratic h).elim

/-- Under the two divisor-residue hypotheses, a prime first denominator
satisfying either target yields a composite first denominator for the sum target. -/
theorem composite_pivot_of_prime {p M d : ℕ} (hpmod : p % 278460 = 1)
    (hlinear : ∀ t : ℕ, 0 < t → t ∣ (p + 5) / 6 → t % 5 = 1)
    (hquadratic : ∀ t : ℕ, 0 < t → t ∣ (p ^ 2 + 5) / 6 → t % 5 = 1)
    (hp : p.Prime) (hpgt : 5 < p) (hM : M.Prime)
    (hlo : p < 5 * M) (hhi : 5 * M ≤ 3 * p)
    (hd : d ∣ M ^ 2) (ht : (5 * M - p) ∣ M + d ∨ (5 * M - p) ∣ 5 * d + 1) :
    ∃ N e : ℕ, 1 < N ∧ ¬ N.Prime ∧ p < 5 * N ∧ 5 * N ≤ 3 * p ∧
      e ∣ N ^ 2 ∧ (5 * N - p) ∣ N + e := by
  obtain ⟨N, e, hN, hNc, hl, hu, he, hs⟩ :=
    small_composite_pivot_of_prime hpmod hlinear hquadratic hp hM hlo hhi hd ht
  have hp2 := Nat.le_trans (by decide : 2 ≤ 5) hpgt.le
  have hbound : p + (p + 1) / 9 + 1 ≤ 3 * p := by
    have hdiv := Nat.div_le_self (p + 1) 9
    omega
  exact ⟨N, e, hN, hNc, hl, hu.trans hbound, he, hs⟩

#print axioms prime_targets_iff
#print axioms composite_pivot_of_prime

end SierpinskiPrimePivot
