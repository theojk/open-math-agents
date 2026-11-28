import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring.Basic
import Lean.Elab.Tactic.Omega

/-! A shift t from (p+4)/5 cannot supply the second pivot witness from t² alone. -/

namespace SierpinskiHeadShift

/-- If d divides t², it has a divisor L of t with L ∣ d and d ≤ L². -/
private theorem intermediate_divisor {d t : ℕ} (ht : 0 < t) (hd : d ∣ t ^ 2) :
    ∃ L : ℕ, 0 < L ∧ L ∣ t ∧ L ∣ d ∧ d ≤ L * L := by
  obtain ⟨x, y, hx, hy, he⟩ := Nat.dvd_mul.mp (show d ∣ t * t by simpa [pow_two] using hd)
  let L := x.lcm y
  have hLt : L ∣ t := Nat.lcm_dvd hx hy
  have hL : 0 < L := Nat.pos_of_dvd_of_pos hLt ht
  have hxL : x ∣ L := Nat.dvd_lcm_left x y
  have hyL : y ∣ L := Nat.dvd_lcm_right x y
  refine ⟨L, hL, hLt, ?_, ?_⟩
  · apply Nat.lcm_dvd
    · exact he ▸ Nat.dvd_mul_right x y
    · exact he ▸ Nat.dvd_mul_left y x
  · rw [← he]
    exact Nat.mul_le_mul (Nat.le_of_dvd hL hxL) (Nat.le_of_dvd hL hyL)

/-- For every positive shift t, no divisor of t² meets the second congruence. -/
theorem second_target_excludes_shift_square {t d : ℕ} (ht : 0 < t) (hd : d ∣ t ^ 2) :
    ¬ (5 * t + 4) ∣ (5 * d + 1) := by
  obtain ⟨L, hL, hLt, hLd, hbound⟩ := intermediate_divisor ht hd
  rintro ⟨j, hj⟩
  have hjpos : 0 < j := by
    by_contra! h
    simp [show j = 0 by omega] at hj
  have hjlt : j < L := by
    by_contra! h
    have hle := Nat.mul_le_mul (show 5 * L + 4 ≤ 5 * t + 4 by
      have := Nat.le_of_dvd ht hLt; omega) h
    rw [← hj] at hle
    rw [Nat.add_mul] at hle
    have hring : 5 * L * L = 5 * (L * L) := by ring1
    omega
  have h4 : 5 * L ∣ 4 * j - 1 := by
    have hd5 := Nat.mul_dvd_mul_left 5 hLd
    have ht5 := Nat.dvd_mul_right_of_dvd (Nat.mul_dvd_mul_left 5 hLt) j
    rw [Nat.add_mul] at hj
    have he : 5 * d - 5 * t * j = 4 * j - 1 := by omega
    exact he ▸ Nat.dvd_sub hd5 ht5
  have := Nat.le_of_dvd (show 0 < 4 * j - 1 by omega) h4
  omega

/-- At M=A+t, fixing A=(p+4)/5, no divisor of the square of the common
factor of M and A can supply the second congruence. -/
theorem second_target_escapes_head {A M t d : ℕ} (ht : 0 < t) (hM : M = A + t)
    (hw : 5 * t + 4 ∣ 5 * d + 1) : ¬ d ∣ (M.gcd A) ^ 2 := by
  intro hd
  have hgM := Nat.gcd_dvd_left M A
  have hgA := Nat.gcd_dvd_right M A
  have hgt : M.gcd A ∣ t := (Nat.dvd_add_iff_right hgA).mpr (hgM.trans (show M ∣ A + t by rw [← hM]))
  exact second_target_excludes_shift_square ht (hd.trans (pow_dvd_pow_of_dvd hgt 2)) hw

/-- A literal second-target witness at a positive shift cannot divide the square
of the original cofactor A, even when A and M have common prime factors. -/
theorem second_target_not_dvd_head_square {A M t d : ℕ} (ht : 0 < t) (hM : M = A + t)
    (hd : d ∣ M ^ 2) (hw : 5 * t + 4 ∣ 5 * d + 1) : ¬ d ∣ A ^ 2 := by
  intro hdA
  apply second_target_escapes_head ht hM hw
  rw [← Nat.pow_gcd_pow]
  exact Nat.dvd_gcd hd hdA

/-- On the neutral cofactor, the same conclusion holds even at shift zero. -/
theorem second_target_not_dvd_h2_head {A M p d : ℕ} (hp : p + 4 = 5 * A)
    (hA : ∀ x : ℕ, x ∣ A → x % 4 = 1) (hl : p < 5 * M)
    (hd : d ∣ M ^ 2) (hw : 5 * M - p ∣ 5 * d + 1) : ¬ d ∣ A ^ 2 := by
  by_cases he : M = A
  · subst M
    have hk : 5 * A - p = 4 := by omega
    rw [hk] at hw
    rintro h
    obtain ⟨x, y, hx, hy, hxy⟩ := Nat.dvd_mul.mp (show d ∣ A * A by simpa [pow_two] using h)
    have hres : d % 4 = 1 := by rw [← hxy, Nat.mul_mod, hA _ hx, hA _ hy]
    omega
  · have hm : M = A + (M - A) := by omega
    have hk : 5 * M - p = 5 * (M - A) + 4 := by omega
    exact second_target_not_dvd_head_square (by omega) hm hd (hk ▸ hw)

/-- Cancelling M and d in the sum target gives two coprime factors whose
product divides M. Conversely any two such factors supply the original divisor. -/
theorem first_target_iff_factors {k M : ℕ} (hM : 0 < M) (hc : k.Coprime M) :
    (∃ d : ℕ, d ∣ M ^ 2 ∧ k ∣ M + d) ↔
    ∃ u v : ℕ, u.Coprime v ∧ u * v ∣ M ∧ k ∣ u + v := by
  constructor
  · rintro ⟨d, hd, hsum⟩
    obtain ⟨g, u, v, hg, huv, hMu, hdv⟩ :=
      Nat.exists_coprime' (Nat.gcd_pos_of_pos_left d hM)
    have hgc := hc.coprime_dvd_right (show g ∣ M from ⟨u, hMu.trans (Nat.mul_comm _ _)⟩)
    have hsum' : k ∣ u + v := by
      rw [hMu, hdv, ← Nat.add_mul] at hsum
      exact hgc.dvd_mul_right.mp hsum
    have hv : v ∣ u ^ 2 * g := by
      apply Nat.dvd_of_mul_dvd_mul_right hg
      rw [← hdv, show u ^ 2 * g * g = M ^ 2 by rw [hMu]; ring1]
      exact hd
    have hvg := (huv.symm.pow_right 2).dvd_of_dvd_mul_left hv
    exact ⟨u, v, huv, hMu ▸ Nat.mul_dvd_mul_left u hvg, hsum'⟩
  · rintro ⟨u, v, _, ⟨b, hb⟩, hsum⟩
    refine ⟨b * v ^ 2, ⟨b * u ^ 2, by rw [hb]; ring1⟩, ?_⟩
    rw [hb, show u * v * b + b * v ^ 2 = (u + v) * (b * v) by ring1]
    exact Nat.dvd_mul_right_of_dvd hsum _

/-- On a neutral H2 head, two factors used in the normalized sum target
cannot both divide the original cofactor, including at the unshifted head. -/
theorem first_factors_escape_h2_head {p A M u v : ℕ} (hp : p + 4 = 5 * A)
    (hA : ∀ x : ℕ, x ∣ A → x % 4 = 1) (hl : p < 5 * M)
    (hprod : u * v ∣ M) (hw : 5 * M - p ∣ u + v) : ¬ (u ∣ A ∧ v ∣ A) := by
  rintro ⟨huA, hvA⟩
  by_cases he : M = A
  · have hk : 5 * M - p = 4 := by omega
    rw [hk] at hw
    have := hA u huA
    have := hA v hvA
    omega
  · have hm : M = A + (M - A) := by omega
    have ht : 0 < M - A := by omega
    have hk : 5 * M - p = 5 * (M - A) + 4 := by omega
    have shift {a : ℕ} (haM : a ∣ M) (haA : a ∣ A) : a ∣ M - A := Nat.dvd_sub haM haA
    have hu := shift ((Nat.dvd_mul_right u v).trans hprod) huA
    have hv := shift ((Nat.dvd_mul_left v u).trans hprod) hvA
    have := Nat.le_of_dvd ht hu
    have := Nat.le_of_dvd ht hv
    have := Nat.pos_of_dvd_of_pos hu ht
    have := Nat.le_of_dvd (show 0 < u + v by omega) hw
    omega

#print axioms second_target_excludes_shift_square
#print axioms second_target_not_dvd_h2_head
#print axioms first_target_iff_factors
#print axioms first_factors_escape_h2_head

end SierpinskiHeadShift
