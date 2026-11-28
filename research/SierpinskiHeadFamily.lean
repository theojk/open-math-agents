import SierpinskiFixedDenominator
import Mathlib.Data.Nat.ModEq

/-! A fixed-denominator family suggested by agy, using the second divisor test
from `SierpinskiFixedDenominator`. -/

namespace SierpinskiHeadFamily

open SierpinskiFixedDenominator

private theorem coprime_four {n : ℕ} (hn : Odd n) : n.Coprime 4 :=
  (Nat.coprime_two_right.mpr hn).pow_right 2

private theorem head_coprime {p A t : ℕ} (hpA : p + 4 = 5 * A) (ht : Odd t)
    (hkA : 5 * t + 4 ∣ A) :
    (5 * t + 4).Coprime p ∧ (5 * t + 4).Coprime (A + t) := by
  let k := 5 * t + 4
  have hk4 : k.Coprime 4 := coprime_four (Nat.odd_iff.mpr (by
    have ht2 := Nat.odd_iff.mp ht
    dsimp [k]
    omega))
  have hkt : k.Coprime t := by
    have h := (Nat.coprime_add_mul_left_right t 4 5).mpr (coprime_four ht)
    simpa [k, Nat.add_comm, Nat.mul_comm] using h.symm
  refine ⟨?_, ?_⟩
  · let g := k.gcd p
    have hgk : g ∣ k := Nat.gcd_dvd_left _ _
    have hgp : g ∣ p := Nat.gcd_dvd_right _ _
    have hgp4 : g ∣ p + 4 := hpA ▸ Nat.dvd_mul_left_of_dvd (hgk.trans hkA) 5
    have hg4 := (Nat.dvd_add_iff_right hgp).mpr hgp4
    exact Nat.dvd_one.mp (hk4.gcd_eq_one ▸ Nat.dvd_gcd hgk hg4)
  · obtain ⟨q, hq⟩ := hkA
    rw [hq, Nat.add_comm (k * q) t, Nat.coprime_add_mul_left_right]
    exact hkt

private theorem head_second_target {p A t : ℕ} (hpA : p + 4 = 5 * A)
    (hkA : 5 * t + 4 ∣ A) (he : 4 * t ∣ (A + t) ^ 2) :
    HasDivisor (5 * t + 4) ((A + t) ^ 2) (p * (A + t)) := by
  refine ⟨4 * t, he, ?_⟩
  calc
    5 * t + 4 ∣ A * (p + 5 * t) := Nat.dvd_mul_right_of_dvd hkA _
    _ = p * (A + t) + 4 * t := by
      calc
        _ = p * A + (5 * A) * t := by ring1
        _ = _ := by rw [← hpA]; ring1

/-- The witness `4 * t` passes the divisor test with shift `p * (A + t)`. -/
theorem fixed_head_of_four_mul_dvd {p A t : ℕ} (hp : p.Prime)
    (hpA : p + 4 = 5 * A) (ht : Odd t) (hkA : 5 * t + 4 ∣ A)
    (he : 4 * t ∣ (A + t) ^ 2) :
    let M := A + t
    ∃ y z : ℕ, 0 < y ∧ 0 < z ∧ 5 * M * y * z = p * (M * y + M * z + y * z) := by
  obtain ⟨hkp, hkM⟩ := head_coprime hpA ht hkA
  exact (fixed_denominator_iff hp (by omega) (by omega) hkp hkM (by omega)).mpr
    (Or.inr (head_second_target hpA hkA he))

private theorem four_mul_dvd_head_square {A t : ℕ} (hA : Odd A) (ht : Odd t)
    (hd : t ∣ A ^ 2) : 4 * t ∣ (A + t) ^ 2 := by
  have hmod : A + t ≡ A [MOD t] := by
    simpa only [add_zero] using
      (Nat.modEq_zero_iff_dvd.mpr (dvd_refl t)).add_left A
  have htM : t ∣ (A + t) ^ 2 :=
    Nat.modEq_zero_iff_dvd.mp ((hmod.pow 2).trans (Nat.modEq_zero_iff_dvd.mpr hd))
  have h4M : 4 ∣ (A + t) ^ 2 :=
    pow_dvd_pow_of_dvd (even_iff_two_dvd.mp (hA.add_odd ht)) 2
  exact (coprime_four ht).symm.mul_dvd_of_dvd_of_dvd h4M htM

/-- For odd `A` and `t`, divisibility of `A ^ 2` by `t` gives the fixed
first denominator `A + t`. -/
theorem fixed_head {p A t : ℕ} (hp : p.Prime) (hpA : p + 4 = 5 * A)
    (hA : Odd A) (ht : Odd t) (hkA : 5 * t + 4 ∣ A) (hd : t ∣ A ^ 2) :
    let M := A + t
    ∃ y z : ℕ, 0 < y ∧ 0 < z ∧ 5 * M * y * z = p * (M * y + M * z + y * z) :=
  fixed_head_of_four_mul_dvd hp hpA ht hkA (four_mul_dvd_head_square hA ht hd)

-- The reverse divisor construction works for composite inputs as well.
private theorem fixed_head_any_p {p A t : ℕ} (hpA : p + 4 = 5 * A)
    (hA : Odd A) (ht : Odd t) (hkA : 5 * t + 4 ∣ A) (hd : t ∣ A ^ 2) :
    let M := A + t
    ∃ y z : ℕ, 0 < y ∧ 0 < z ∧ 5 * M * y * z = p * (M * y + M * z + y * z) := by
  let M := A + t
  let k := 5 * t + 4
  have hnum : 5 * M = p + k := by dsimp [M, k]; omega
  have hB : 0 < p * M := Nat.mul_pos (by omega) (by dsimp [M]; omega)
  obtain ⟨hkp, hkM⟩ := head_coprime hpA ht hkA
  obtain ⟨e, he, hsum⟩ := head_second_target hpA hkA (four_mul_dvd_head_square hA ht hd)
  have hdiv : HasDivisor k ((p * M) ^ 2) (p * M) := by
    refine ⟨e, ?_, hsum⟩
    rw [Nat.mul_pow]
    exact Nat.dvd_mul_left_of_dvd he _
  obtain ⟨y, z, hy, hz, hyz⟩ :=
    (twoTerms_iff_divisor (show 0 < k by dsimp [k]; omega) hB (hkp.mul_right hkM)).mpr hdiv
  refine ⟨y, z, hy, hz, ?_⟩
  change k * y * z = p * M * (y + z) at hyz
  calc
    5 * M * y * z = k * y * z + p * y * z := by rw [hnum]; ring1
    _ = p * (M * y + M * z + y * z) := by rw [hyz]; ring1

/-- The choice `t = 5` works for every odd multiple of 145. -/
theorem fixed_head_five {p A : ℕ} (hpA : p + 4 = 5 * A) (hA : Odd A)
    (h145 : 145 ∣ A) :
    let M := A + 5
    ∃ y z : ℕ, 0 < y ∧ 0 < z ∧ 5 * M * y * z = p * (M * y + M * z + y * z) :=
  fixed_head_any_p (t := 5) hpA hA (Nat.odd_iff.mpr (by decide))
    ((by decide : 29 ∣ 145).trans h145)
    (((by decide : 5 ∣ 145).trans h145).trans (by simp [pow_two]))

/-- The choice `t = 29` works for every odd multiple of 4321. -/
theorem fixed_head_twenty_nine {p A : ℕ} (hpA : p + 4 = 5 * A) (hA : Odd A)
    (h4321 : 4321 ∣ A) :
    let M := A + 29
    ∃ y z : ℕ, 0 < y ∧ 0 < z ∧ 5 * M * y * z = p * (M * y + M * z + y * z) :=
  fixed_head_any_p (t := 29) hpA hA (Nat.odd_iff.mpr (by decide))
    ((by decide : 149 ∣ 4321).trans h4321)
    (((by decide : 29 ∣ 4321).trans h4321).trans (by simp [pow_two]))

#print axioms fixed_head_of_four_mul_dvd
#print axioms fixed_head
#print axioms fixed_head_five
#print axioms fixed_head_twenty_nine

end SierpinskiHeadFamily
