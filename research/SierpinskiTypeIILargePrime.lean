import SierpinskiLargeHeadPrime

/-! A large prime in the neutral head avoids all three Type II denominators. -/

namespace SierpinskiTypeIILargePrime

private theorem pivot_bound {p r s k h w : ℕ}
    (hr : 0 < r) (hs : 0 < s) (hh : 0 < h) (hw : 0 < w)
    (hsum : r + s = k * h) (hprod : 5 * (w * r * s) = p + k) :
    4 * (w * r * s) ≤ p + 1 := by
  have hrs : r + s ≤ r * s + 1 := by
    obtain ⟨R, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
    obtain ⟨S, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
    simp only [Nat.succ_eq_add_one]
    nlinarith only [Nat.zero_le (R * S)]
  have hrsm : r * s ≤ w * r * s := by
    simpa only [mul_assoc, one_mul] using Nat.mul_le_mul_right (r * s) (show 1 ≤ w from hw)
  have hk : k ≤ r + s := by
    rw [hsum]
    simpa only [mul_one] using Nat.mul_le_mul_left k (show 1 ≤ h from hh)
  omega

private theorem multiplier_avoids_prime {p a Q r s k h w : ℕ}
    (hpA : p + 4 = 5 * (a * Q)) (hlarge : 40 * a ^ 2 < Q)
    (hr : 0 < r) (hh : 0 < h) (hw : 0 < w) (hrs : r ≤ s) (hk : 4 ≤ k)
    (hsum : r + s = k * h) (hprod : 5 * (w * r * s) = p + k)
    (hbound : 4 * (w * r * s) ≤ p + 1) : ¬ Q ∣ h := by
  intro hQh
  have hQle := Nat.le_of_dvd hh hQh
  have hkh : k * h ≤ 2 * s := by omega
  have hsmall : w * r * k ≤ 3 * a := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < Q)
    calc
      w * r * k * Q ≤ w * r * k * h := Nat.mul_le_mul_left _ hQle
      _ = (w * r) * (k * h) := by ring
      _ ≤ (w * r) * (2 * s) := Nat.mul_le_mul_left _ hkh
      _ = 2 * (w * r * s) := by ring
      _ ≤ 3 * (a * Q) := by omega
      _ = 3 * a * Q := by ring
  have hfour : 4 * (w * r) ≤ w * r * k := by
    simpa only [Nat.mul_comm (w * r) 4] using Nat.mul_le_mul_left (w * r) hk
  have hwr : w * r ≤ a := by omega
  have hrwr : r ≤ w * r := by
    simpa only [one_mul] using Nat.mul_le_mul_right r (show 1 ≤ w from hw)
  have hrle := hrwr.trans hwr
  have hkle : k ≤ 3 * a := by
    have hwrpos : 0 < w * r := by positivity
    have hle : k ≤ w * r * k := by
      simpa only [one_mul] using Nat.mul_le_mul_right k (show 1 ≤ w * r from hwrpos)
    exact hle.trans hsmall
  -- Adding the head multiple to the candidate remainder gives a multiple of `r + s`.
  have hshift : p + k + 5 * (w * r) * r = 5 * (w * r) * (r + s) := calc
    _ = 5 * (w * r * s) + 5 * (w * r) * r := by rw [hprod]
    _ = _ := by ring
  have hQhead : Q ∣ 5 * (a * Q) := dvd_mul_of_dvd_right (dvd_mul_left Q a) 5
  have hQsum : Q ∣ r + s := hsum ▸ dvd_mul_of_dvd_right hQh k
  have hQshift : Q ∣ k + 5 * (w * r) * r - 4 := by
    apply (Nat.dvd_add_iff_left hQhead).mpr
    rw [show k + 5 * (w * r) * r - 4 + 5 * (a * Q) = 5 * (w * r) * (r + s) by omega]
    exact dvd_mul_of_dvd_right hQsum _
  have hpos : 0 < 5 * (w * r) * r := by positivity
  have hsq : 5 * (w * r) * r ≤ 5 * a ^ 2 := by
    calc
      _ = 5 * ((w * r) * r) := by ring
      _ ≤ 5 * (a * a) := Nat.mul_le_mul_left 5 (Nat.mul_le_mul hwr hrle)
      _ = _ := by ring
  have ha2 := Nat.le_self_pow (by decide : 2 ≠ 0) a
  have hQlt : k + 5 * (w * r) * r - 4 < Q := by omega
  exact (Nat.not_le_of_gt hQlt) (Nat.le_of_dvd (by omega) hQshift)

/-- For a neutral head `a * Q` with `Q > 40 * a^2`, each of the three
denominators in the Type II parametrization avoids `Q`. -/
theorem denominators_avoid_prime {p a Q r s k h w : ℕ}
    (hp : p.Prime) (hp5 : 5 < p) (hpmod : p % 5 = 1)
    (hQ : Q.Prime) (hpA : p + 4 = 5 * (a * Q))
    (hlarge : 40 * a ^ 2 < Q) (hA : ∀ d : ℕ, d ∣ a * Q → d % 4 = 1)
    (hr : 0 < r) (hs : 0 < s) (hrs : r ≤ s)
    (hsum : r + s = k * h) (heq : 5 * w * r * s = p + k) :
    (¬ Q ∣ w * r * s) ∧ (¬ Q ∣ p * w * h * r) ∧ (¬ Q ∣ p * w * h * s) := by
  have hprod : 5 * (w * r * s) = p + k := by simpa only [mul_assoc] using heq
  have ha := Nat.pos_of_mul_pos_right (show 0 < a * Q by omega)
  have hh := Nat.pos_of_mul_pos_left (show 0 < k * h by omega)
  have hm : 0 < w * r * s := by omega
  have hw := Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_right hm)
  have hp0 := hp.pos
  have hk : 4 ≤ k := by omega
  have hbound := pivot_bound hr hs hh hw hsum hprod
  have hsplit : 5 * (w * r * s) * (p * w * h * r) * (p * w * h * s) =
      p * ((w * r * s) * (p * w * h * r) + (w * r * s) * (p * w * h * s) +
        (p * w * h * r) * (p * w * h * s)) := calc
    _ = (p ^ 2 * w ^ 2 * h ^ 2 * r * s) * (5 * (w * r * s)) := by ring
    _ = (p ^ 2 * w ^ 2 * h ^ 2 * r * s) * (p + k) := by rw [hprod]
    _ = (p ^ 2 * w ^ 2 * h * r * s) * (p * h + k * h) := by ring
    _ = (p ^ 2 * w ^ 2 * h * r * s) * (p * h + (r + s)) := by rw [hsum]
    _ = _ := by ring
  have hM := SierpinskiLargeHeadPrime.split_avoids_prime hp hp5 hQ ha hpA hlarge hA
    (by omega) (by omega) (by positivity) (by positivity) hsplit
  have hhQ := multiplier_avoids_prime hpA hlarge hr hh hw hrs hk hsum hprod hbound
  have hpQ : ¬ Q ∣ p := by
    intro hd
    have hQhead : Q ∣ p + 4 := by
      rw [hpA]
      exact dvd_mul_of_dvd_right (dvd_mul_left Q a) 5
    have hQfour := Nat.le_of_dvd (by decide : 0 < 4) ((Nat.dvd_add_iff_right hd).mpr hQhead)
    have ha2 := Nat.le_self_pow (by decide : 2 ≠ 0) a
    omega
  refine ⟨hM, ?_⟩
  simp only [hQ.dvd_mul, not_or] at hM
  obtain ⟨⟨hwQ, hrQ⟩, hsQ⟩ := hM
  simp [hQ.dvd_mul, hpQ, hwQ, hhQ, hrQ, hsQ]

#print axioms denominators_avoid_prime

end SierpinskiTypeIILargePrime
