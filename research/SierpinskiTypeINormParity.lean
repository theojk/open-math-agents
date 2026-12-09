import SierpinskiNormParity
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Parity restrictions for square-weight Type I factors and for transfer factors. -/

namespace SierpinskiTypeINormParity

/-- Cancelling `p` from the balance when `H = p * k` gives a positive
three-term split of `5`, with denominators `k * r`, `k * s`, and `r * s`. -/
private theorem not_dvd_scale {p H r s : ℕ} (hp : 0 < p) (hH : 0 < H)
    (hr : 0 < r) (hs : 0 < s) (hbalance : 5 * H * (r * s) = p * (r + s) + H) :
    ¬ p ∣ H := by
  rintro ⟨k, rfl⟩
  have hk := Nat.pos_of_mul_pos_left hH
  have hcancel : 5 * (k * r * s) = r + s + k := by
    apply Nat.eq_of_mul_eq_mul_left hp
    calc
      _ = 5 * (p * k) * (r * s) := by ring
      _ = p * (r + s) + p * k := hbalance
      _ = _ := by ring
  have hrle := (Nat.le_mul_of_pos_left r hk).trans (Nat.le_mul_of_pos_right (k * r) hs)
  have hsle : s ≤ k * r * s := Nat.le_mul_of_pos_left s (Nat.mul_pos hk hr)
  have hkle := (Nat.le_mul_of_pos_right k hr).trans (Nat.le_mul_of_pos_right (k * r) hs)
  have hpos : 0 < k * r * s := by positivity
  omega

/-- The two denominators reconstructed from the factors avoid multiples of four. -/
private theorem four_not_dvd_of_scaled_factors {p H r s U V : ℕ}
    (hp : p.Prime) (hp20 : p % 20 = 1)
    (hprod : U * V = p ^ 2 + 5 * H ^ 2)
    (hU : 5 * (H * r) = p + U) (hV : 5 * (H * s) = p + V) :
    (¬ 4 ∣ H * r) ∧ (¬ 4 ∣ H * s) := by
  have hp_pos := hp.pos
  have hr_prod : 0 < H * r := by omega
  have hs_prod : 0 < H * s := by omega
  have hH := Nat.pos_of_mul_pos_right hr_prod
  have hbalance : 5 * H * (r * s) = p * (r + s) + H := by
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 5 * H)
    calc
      _ = (5 * (H * r)) * (5 * (H * s)) := by ring
      _ = (p + U) * (p + V) := by rw [hU, hV]
      _ = p * ((p + U) + (p + V)) + 5 * H ^ 2 := by
        calc
          _ = p * (U + V) + p ^ 2 + U * V := by ring
          _ = _ := by rw [hprod]; ring
      _ = _ := by rw [← hU, ← hV]; ring
  have hH_ndvd := not_dvd_scale hp_pos hH (Nat.pos_of_mul_pos_left hr_prod)
    (Nat.pos_of_mul_pos_left hs_prod) hbalance
  have hfive : ¬ p ∣ 5 := by
    intro hd
    have hp_le := Nat.le_of_dvd (by decide : 0 < 5) hd
    have hp_two := hp.two_le
    omega
  have hcop : p.Coprime (U * V) := hp.coprime_iff_not_dvd.mpr fun hdiv => by
    have hp_sq : p ∣ p ^ 2 := by rw [pow_two]; exact dvd_mul_right p p
    have hnorm : p ∣ 5 * H ^ 2 := (Nat.dvd_add_iff_right hp_sq).mpr (hprod ▸ hdiv)
    exact hH_ndvd (hp.dvd_of_dvd_pow ((hp.dvd_mul.mp hnorm).resolve_left hfive))
  have hU_dvd : U ∣ U * V := dvd_mul_right U V
  have hV_dvd : V ∣ U * V := dvd_mul_left V U
  exact ⟨SierpinskiNormParity.four_not_dvd_of_five_mul_eq_add hp20
      (hcop.coprime_dvd_right hU_dvd) (hprod ▸ hU_dvd) hU,
    SierpinskiNormParity.four_not_dvd_of_five_mul_eq_add hp20
      (hcop.coprime_dvd_right hV_dvd) (hprod ▸ hV_dvd) hV⟩

/-- For square weight `w`, neither secondary Type I denominator is a multiple of four. -/
theorem four_not_dvd_typeI_denominators {p w a h r s : ℕ}
    (hp : p.Prime) (hp20 : p % 20 = 1) (hw : w = a ^ 2)
    (hprod : (5 * (w * h * r) - p) * (5 * (w * h * s) - p) = p ^ 2 + 5 * w * h ^ 2) :
    (¬ 4 ∣ w * h * r) ∧ (¬ 4 ∣ w * h * s) := by
  subst w
  let U := 5 * (a ^ 2 * h * r) - p
  let V := 5 * (a ^ 2 * h * s) - p
  have hnorm : U * V = p ^ 2 + 5 * (a * h) ^ 2 := by
    change (5 * (a ^ 2 * h * r) - p) * (5 * (a ^ 2 * h * s) - p) = _
    rw [hprod]
    ring
  have hp_pos := hp.pos
  have hpos : 0 < U * V := by rw [hnorm]; positivity
  have hscale (t : ℕ) : (a * h) * (a * t) = a ^ 2 * h * t := by ring
  have hsum (t : ℕ) (ht : 0 < 5 * (a ^ 2 * h * t) - p) :
      5 * ((a * h) * (a * t)) = p + (5 * (a ^ 2 * h * t) - p) := by
    rw [hscale]
    omega
  simpa only [hscale] using four_not_dvd_of_scaled_factors hp hp20 hnorm
    (hsum r (Nat.pos_of_mul_pos_right hpos)) (hsum s (Nat.pos_of_mul_pos_left hpos))

/-- A transfer factor pair with scale divisible by four is impossible. -/
theorem no_transfer_factors_of_four_dvd {p H U V : ℕ}
    (hp : p.Prime) (hp20 : p % 20 = 1) (hfour : 4 ∣ H)
    (hprod : U * V = p ^ 2 + 5 * H ^ 2)
    (hU : 5 * H ∣ p + U) (hV : 5 * H ∣ p + V) : False := by
  obtain ⟨r, hr⟩ := hU
  obtain ⟨s, hs⟩ := hV
  have hparity := four_not_dvd_of_scaled_factors hp hp20 hprod
    (by simpa only [mul_assoc] using hr.symm) (by simpa only [mul_assoc] using hs.symm)
  exact hparity.1 (dvd_mul_of_dvd_left hfour r)

#print axioms four_not_dvd_typeI_denominators
#print axioms no_transfer_factors_of_four_dvd

end SierpinskiTypeINormParity
