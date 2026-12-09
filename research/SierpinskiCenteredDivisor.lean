import SierpinskiMinimalWeight
import Init.Data.Nat.Coprime

/-! Centered square divisors encode positive multiplicative witnesses with a divisible sum. -/

namespace SierpinskiCenteredDivisor

open SierpinskiMinimalWeight (Witness)

/-- The left factor of a witness supplies the square in the divisor. -/
theorem divisor_of_witness {k n w r s : ℕ} (h : Witness n k w r s) :
    w * r ^ 2 ∣ n ^ 2 ∧ k ∣ w * r ^ 2 + n := by
  constructor
  · refine ⟨w * s ^ 2, ?_⟩
    rw [h.factorization]
    simp only [pow_two]
    ac_rfl
  · rw [h.factorization, pow_two, ← Nat.mul_assoc w r r, ← Nat.mul_add]
    exact Nat.dvd_mul_left_of_dvd h.sum_dvd (w * r)

/-- Dividing `d` and `n` by their gcd recovers a witness with coprime factors
and reproduces the original divisor. -/
theorem witness_of_divisor {k n d : ℕ} (hn : 0 < n) (hkn : Nat.Coprime k n)
    (hd : d ∣ n ^ 2) (hsum : k ∣ d + n) :
    ∃ w r s, Witness n k w r s ∧ Nat.Coprime r s ∧ d = w * r ^ 2 := by
  let g := Nat.gcd d n
  let r := d / g
  let s := n / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_right d hn
  have hd_eq : d = g * r := (Nat.mul_div_cancel' (Nat.gcd_dvd_left d n)).symm
  have hn_eq : n = g * s := (Nat.mul_div_cancel' (Nat.gcd_dvd_right d n)).symm
  have hrs : Nat.Coprime r s := Nat.coprime_div_gcd_div_gcd hg
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd (pow_pos hn 2)
  have hr : 0 < r := Nat.pos_of_mul_pos_left (hd_eq ▸ hd_pos)
  have hs : 0 < s := Nat.pos_of_mul_pos_left (hn_eq ▸ hn)
  have hscaled : g * r ∣ (g * s) ^ 2 := by rwa [← hd_eq, ← hn_eq]
  rw [Nat.mul_pow, pow_two g, Nat.mul_assoc] at hscaled
  have hrg : r ∣ g := (hrs.pow_right 2).dvd_of_dvd_mul_right
    (Nat.dvd_of_mul_dvd_mul_left hg hscaled)
  have hkg : Nat.Coprime k g := hkn.coprime_dvd_right (Nat.gcd_dvd_right d n)
  have hksum : k ∣ r + s := hkg.dvd_of_dvd_mul_left (by
    rwa [Nat.mul_add, ← hd_eq, ← hn_eq])
  obtain ⟨w, hw⟩ := hrg
  have hw_pos : 0 < w := Nat.pos_of_mul_pos_left (hw ▸ hg)
  refine ⟨w, r, s, ⟨hw_pos, hr, hs, ?_, hksum⟩, hrs, ?_⟩
  · rw [hn_eq, hw]
    ac_rfl
  · rw [hd_eq, hw, pow_two]
    ac_rfl

/-- The centered square-divisor criterion for any modulus coprime to `n`. -/
theorem exists_witness_iff {k n : ℕ} (hn : 0 < n) (hkn : Nat.Coprime k n) :
    (∃ w r s, Witness n k w r s) ↔ (∃ d, d ∣ n ^ 2 ∧ k ∣ d + n) := by
  constructor
  · rintro ⟨w, r, s, h⟩
    exact ⟨w * r ^ 2, divisor_of_witness h⟩
  · rintro ⟨d, hd, hsum⟩
    obtain ⟨w, r, s, h, _, _⟩ := witness_of_divisor hn hkn hd hsum
    exact ⟨w, r, s, h⟩

/-- The fixed-offset normal-form witness for a numerator equal to `5 * n`. -/
theorem normalFormWitness_iff {k n a : ℕ} (hn : 0 < n) (hkn : Nat.Coprime k n)
    (ha : 5 * n = a) :
    (∃ r s : ℕ, 0 < r ∧ 0 < s ∧ 0 < k ∧ k ∣ r + s ∧ 5 * r * s ∣ a) ↔
      (∃ d, d ∣ n ^ 2 ∧ k ∣ d + n) := by
  rw [← exists_witness_iff hn hkn]
  constructor
  · rintro ⟨r, s, hr, hs, _, hsum, w, hw⟩
    have hfactor : n = w * r * s := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 5) (by
      calc
        5 * n = a := ha
        _ = (5 * r * s) * w := hw
        _ = 5 * (w * r * s) := by ac_rfl)
    have hw_pos : 0 < w := Nat.pos_of_mul_pos_right
      (Nat.pos_of_mul_pos_right (hfactor ▸ hn))
    exact ⟨w, r, s, hw_pos, hr, hs, hfactor, hsum⟩
  · rintro ⟨w, r, s, h⟩
    have hk := Nat.pos_of_dvd_of_pos h.sum_dvd (Nat.add_pos_left h.left_pos s)
    refine ⟨r, s, h.left_pos, h.right_pos, hk, h.sum_dvd, w, ?_⟩
    rw [← ha, h.factorization]
    ac_rfl

#print axioms divisor_of_witness
#print axioms witness_of_divisor
#print axioms exists_witness_iff
#print axioms normalFormWitness_iff

end SierpinskiCenteredDivisor
