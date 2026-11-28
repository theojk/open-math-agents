import SierpinskiFixedDenominator
import Mathlib.Data.Nat.ModEq

/-! An elementary obstruction to a prescribed first denominator in `5/p`. -/

namespace SierpinskiHeadObstruction

open SierpinskiFixedDenominator

private theorem no_base_divisor {k b : ℕ} (hb : 0 < b) (hgap : 2 * b < k)
    (hcop : k.Coprime b) : ¬ HasDivisor k (b ^ 2) b := by
  intro hd
  obtain ⟨y, z, hy, hz, heq⟩ := (twoTerms_iff_divisor (by omega) hb hcop).mpr hd
  have hsum : y + z ≤ 2 * (y * z) := by
    have hyle := Nat.le_mul_of_pos_right y hz
    have hzle := Nat.le_mul_of_pos_left z hy
    omega
  have hlt : b * (y + z) < k * y * z := calc
    _ ≤ b * (2 * (y * z)) := Nat.mul_le_mul_left b hsum
    _ = (2 * b) * (y * z) := by ring1
    _ < k * (y * z) := Nat.mul_lt_mul_of_pos_right hgap (Nat.mul_pos hy hz)
    _ = k * y * z := (Nat.mul_assoc k y z).symm
  exact (Nat.ne_of_lt hlt) heq.symm

/-- Both fixed-denominator divisor tests reduce to the same impossible test
on `b²` when `p` and every divisor of `Q²` are `1` modulo `k`. -/
theorem fixed_denominator_escape_obstruction {r p Q : ℕ} (hp : p.Prime)
    (hpmod : p ≡ 1 [MOD 5 * r + 4])
    (hQmod : ∀ d : ℕ, d ∣ Q ^ 2 → d ≡ 1 [MOD 5 * r + 4]) :
    let b := r + 1
    let k := 5 * r + 4
    let M := b * Q
    5 * M = p + k →
      ¬ ∃ y z : ℕ, 0 < y ∧ 0 < z ∧
        5 * M * y * z = p * (M * y + M * z + y * z) := by
  intro b k M hpiv
  have hb : 0 < b := by dsimp [b]; omega
  have hgap : 2 * b < k := by dsimp [b, k]; omega
  have hk : 0 < k := by omega
  have hM : 0 < M := by omega
  have hcopb : k.Coprime b := by
    apply Nat.Coprime.coprime_dvd_right (Nat.dvd_mul_left b 5)
    rw [show 5 * b = k + 1 by dsimp [b, k]; omega]
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right k)
  have coprime_of_residue {n : ℕ} (hn : n ≡ 1 [MOD k]) : k.Coprime n :=
    (Nat.coprime_of_mul_modEq_one 1 (show n * 1 ≡ 1 [MOD k] by simpa using hn)).symm
  have hQres : Q ≡ 1 [MOD k] := hQmod Q (by rw [pow_two]; exact Nat.dvd_mul_right Q Q)
  have hMres : M ≡ b [MOD k] := by
    simpa only [M, Nat.mul_one] using hQres.mul_left b
  have hpMres : p * M ≡ b [MOD k] := by
    simpa only [Nat.one_mul] using hpmod.mul hMres
  have reduce {shift : ℕ} (hshift : shift ≡ b [MOD k]) :
      HasDivisor k (M ^ 2) shift → HasDivisor k (b ^ 2) b := by
    rintro ⟨d, hd, hsum⟩
    have hd' : d ∣ b ^ 2 * Q ^ 2 := by simpa only [M, Nat.mul_pow] using hd
    obtain ⟨a, q, ha, hq, rfl⟩ := Nat.dvd_mul.mp hd'
    have hprod : a * q ≡ a [MOD k] := by
      simpa only [Nat.mul_one] using (hQmod q hq).mul_left a
    exact ⟨a, ha, Nat.modEq_zero_iff_dvd.mp ((hshift.add hprod).symm.trans hsum.modEq_zero_nat)⟩
  intro hsplit
  have hcopM : k.Coprime M := hcopb.mul_right (coprime_of_residue hQres)
  have htests := (fixed_denominator_iff hp hk hM (coprime_of_residue hpmod) hcopM hpiv).mp hsplit
  exact no_base_divisor hb hgap hcopb (htests.elim (reduce hMres) (reduce hpMres))

#print axioms fixed_denominator_escape_obstruction

end SierpinskiHeadObstruction
