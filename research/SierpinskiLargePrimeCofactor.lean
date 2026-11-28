import SierpinskiDivisorSwap
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.GCD.Basic

/-! Restrict the divisor-swap search when (p-1)/5 has a large prime factor. -/

namespace SierpinskiLargePrimeCofactor

open SierpinskiDivisorSwap

def DivisorWitness (p r h : ℕ) : Prop :=
  ∃ d : ℕ, 0 < d ∧ d ∣ h * p + r ∧ 5 * r * h ∣ d + 1

/-- Cancelling a common factor of r and h preserves existence of a Type II witness.
The offset stays fixed, while the multiplier absorbs the square of the factor. -/
private theorem cancel_pair {p r h g R H : ℕ} (hg : 0 < g)
    (hr : r = R * g) (hh : h = H * g)
    (hwit : ∃ s w : ℕ, 0 < s ∧ 0 < w ∧ TypeII p r h s w) :
    ∃ s w : ℕ, 0 < s ∧ 0 < w ∧ TypeII p R H s w := by
  obtain ⟨s, w, hs, hw, k, hk, hsum, heq⟩ := hwit
  have hd1 : g ∣ r + s := ⟨k * H, by rw [hsum, hh]; ring1⟩
  have hd2 : g ∣ r := ⟨R, by rw [hr]; ring1⟩
  have hd : g ∣ s := by simpa using Nat.dvd_sub hd1 hd2
  obtain ⟨S, hS⟩ := hd
  have hpos : 0 < S := by
    by_contra! hz
    simp [show S = 0 by omega] at hS
    omega
  refine ⟨S, w * g * g, hpos, Nat.mul_pos (Nat.mul_pos hw hg) hg, k, hk, ?_, ?_⟩
  · apply Nat.eq_of_mul_eq_mul_left hg
    calc
      g * (R + S) = r + s := by rw [hr, hS]; ring1
      _ = _ := by rw [hsum, hh]; ring1
  · calc
      _ = 5 * w * r * s := by rw [hr, hS]; ring1
      _ = _ := heq

/-- Without the large prime condition, common factors of the parameter pair
can still be removed, and the smaller pair product divides the original. -/
theorem coprime_pair {p r h : ℕ} (hr : 0 < r) (hh : 0 < h) (hd : DivisorWitness p r h) :
    ∃ R H : ℕ, 0 < R ∧ 0 < H ∧ R.Coprime H ∧ R * H ∣ r * h ∧ DivisorWitness p R H := by
  obtain ⟨g, R, H, hg, hcop, er, eh⟩ := Nat.exists_coprime' (Nat.gcd_pos_of_pos_left h hr)
  have hR : 0 < R := by
    by_contra! hz
    simp [show R = 0 by omega] at er
    omega
  have hH : 0 < H := by
    by_contra! hz
    simp [show H = 0 by omega] at eh
    omega
  refine ⟨R, H, hR, hH, hcop, ⟨g * g, by rw [er, eh]; ring1⟩, ?_⟩
  exact (exists_typeII_iff_divisor hR hH).mp
    (cancel_pair hg er eh ((exists_typeII_iff_divisor hr hh).mpr hd))

/-- If (p-1)/5=Cq with q prime and q>C, every successful pair with rh dividing Cq
already has rh dividing C. -/
theorem pair_dvd_small_cofactor {p C q r h : ℕ} (hq : q.Prime) (hC : C < q)
    (hp : p = 1 + 5 * C * q) (hr : 0 < r) (hh : 0 < h)
    (hprod : r * h ∣ C * q) (hd : DivisorWitness p r h) : r * h ∣ C := by
  obtain ⟨t, ht⟩ := hprod
  have hp' : p = 1 + 5 * r * h * t := by
    calc
      p = 1 + 5 * (C * q) := by rw [hp]; ring1
      _ = _ := by rw [ht]; ring1
  obtain ⟨s, w, _, hw, hII⟩ := (exists_typeII_iff_divisor hr hh).mpr hd
  obtain ⟨j, l, _, _, _, _, _, hrle, hhle⟩ := small_parameters_of_typeII hr hh hw hp' hII
  have hcop : q.Coprime (r * h) := hq.coprime_iff_not_dvd.mpr (by
    intro hlarge
    obtain ⟨u, hu⟩ := hlarge
    have hu0 : 0 < u := Nat.pos_of_mul_pos_left (hu ▸ Nat.mul_pos hr hh)
    have eq : q * C = q * (u * t) := by
      calc
        q * C = C * q := Nat.mul_comm _ _
        _ = r * h * t := ht
        _ = _ := by rw [hu]; ring1
    have htle : t ≤ C := by
      rw [Nat.eq_of_mul_eq_mul_left hq.pos eq]
      simpa using Nat.mul_le_mul_right t hu0
    rcases hq.dvd_mul.mp (show q ∣ r * h from ⟨u, hu⟩) with hqr | hqh
    · have := Nat.le_of_dvd hr hqr
      omega
    · have := Nat.le_of_dvd hh hqh
      omega)
  exact hcop.symm.dvd_of_dvd_mul_right ⟨t, ht⟩

theorem search_iff_small_coprime_pairs {p C q : ℕ} (hq : q.Prime) (hC : C < q)
    (hp : p = 1 + 5 * C * q) :
    (∃ r h : ℕ, 0 < r ∧ 0 < h ∧ r * h ∣ C * q ∧ DivisorWitness p r h) ↔
    (∃ r h : ℕ, 0 < r ∧ 0 < h ∧ r.Coprime h ∧ r * h ∣ C ∧ DivisorWitness p r h) := by
  constructor
  · rintro ⟨r, h, hr, hh, hprod, hd⟩
    obtain ⟨R, H, hR, hH, hcop, hdvd, hnew⟩ := coprime_pair hr hh hd
    exact ⟨R, H, hR, hH, hcop, Nat.dvd_trans hdvd (pair_dvd_small_cofactor hq hC hp hr hh hprod hd), hnew⟩
  · rintro ⟨r, h, hr, hh, _, hdvd, hd⟩
    exact ⟨r, h, hr, hh, Nat.dvd_trans hdvd (Nat.dvd_mul_right C q), hd⟩

#print axioms coprime_pair
#print axioms search_iff_small_coprime_pairs

end SierpinskiLargePrimeCofactor
