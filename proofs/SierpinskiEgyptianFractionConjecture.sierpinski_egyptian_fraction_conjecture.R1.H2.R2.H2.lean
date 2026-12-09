import OMAReductions.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R1_H2_R2

-- Credit: @theojk
-- The modulo-13 table and denominator construction come from the project's
-- SierpinskiResidueCover and SierpinskiPrimeNormalForm (checkpoint 7c05a45).

namespace SierpinskiThirteen

private abbrev NormalForm (p : ℕ) : Prop :=
  ∃ r s k : ℕ, 0 < r ∧ 0 < s ∧ 0 < k ∧ k ∣ r + s ∧
    (5 * r * s ∣ p + k ∨ 5 * r * s ∣ p * k + 1)

private theorem progression {p M q : ℕ} (hp : p % M = 1) :
    p = M * (q * (p / M / q) + p / M % q) + 1 := by
  rw [Nat.add_comm _ (p / M % q), Nat.mod_add_div]
  simpa [hp, Nat.add_comm] using (Nat.mod_add_div p M).symm

private theorem not_prime_of_dvd {p d : ℕ} (hd : d ∣ p) (h₁ : 1 < d) (h₂ : d < p) :
    ¬ Nat.Prime p := by
  intro hp
  rcases (Nat.dvd_prime hp).mp hd with h | h <;> omega

private theorem cover_16380 {p : ℕ} (hp : Nat.Prime p) (hlarge : 18001 < p)
    (hbase : p % 1260 = 1) (hnext : p % 16380 ≠ 1) : NormalForm p := by
  let n := p / 1260 / 13
  have hprog : p = 16380 * n + 1260 * (p / 1260 % 13) + 1 := by
    have h := progression (q := 13) hbase
    change p = 1260 * (13 * n + p / 1260 % 13) + 1 at h
    omega
  have hcases :
      p / 1260 % 13 = 1 ∨ p / 1260 % 13 = 2 ∨ p / 1260 % 13 = 3 ∨
      p / 1260 % 13 = 4 ∨ p / 1260 % 13 = 5 ∨ p / 1260 % 13 = 6 ∨
      p / 1260 % 13 = 7 ∨ p / 1260 % 13 = 8 ∨ p / 1260 % 13 = 9 ∨
      p / 1260 % 13 = 10 ∨ p / 1260 % 13 = 11 ∨ p / 1260 % 13 = 12 := by
    omega
  rcases hcases with hj | hj | hj | hj | hj | hj | hj | hj | hj | hj | hj | hj
  · -- j = 1: every term is divisible by 13.
    exact (not_prime_of_dvd (d := 13) (by omega) (by decide) (by omega) hp).elim
  · -- j = 2: fixed Type II.
    rw [show p = 16380 * n + 2521 by omega]
    exact ⟨1, 13, 14, by decide, by omega, by decide,
      ⟨1, by omega⟩, Or.inl ⟨(252 * n + 39), by omega⟩⟩
  · -- j = 3: affine Type II.
    rw [show p = 16380 * n + 3781 by omega]
    exact ⟨4, (819 * n + 191), 39, by decide, by omega, by decide,
      ⟨(21 * n + 5), by omega⟩, Or.inl ⟨1, by omega⟩⟩
  · -- j = 4: fixed Type I.
    rw [show p = 16380 * n + 5041 by omega]
    exact ⟨1, 26, 9, by decide, by omega, by decide,
      ⟨3, by omega⟩, Or.inr ⟨(1134 * n + 349), by omega⟩⟩
  · -- j = 5: affine Type I.
    rw [show p = 16380 * n + 6301 by omega]
    exact ⟨26, (6174 * n + 2375), 49, by decide, by omega, by decide,
      ⟨(126 * n + 49), by omega⟩, Or.inr ⟨1, by omega⟩⟩
  · -- j = 6: affine Type II.
    rw [show p = 16380 * n + 7561 by omega]
    exact ⟨1, (3276 * n + 1520), 39, by decide, by omega, by decide,
      ⟨(84 * n + 39), by omega⟩, Or.inl ⟨1, by omega⟩⟩
  · -- j = 7: affine Type I.
    rw [show p = 16380 * n + 8821 by omega]
    exact ⟨13, (11214 * n + 6039), 89, by decide, by omega, by decide,
      ⟨(126 * n + 68), by omega⟩, Or.inr ⟨2, by omega⟩⟩
  · -- j = 8: affine Type II.
    rw [show p = 16380 * n + 10081 by omega]
    exact ⟨2, (1638 * n + 1012), 39, by decide, by omega, by decide,
      ⟨(42 * n + 26), by omega⟩, Or.inl ⟨1, by omega⟩⟩
  · -- j = 9: affine Type I.
    rw [show p = 16380 * n + 11341 by omega]
    exact ⟨13, (6264 * n + 4337), 174, by decide, by omega, by decide,
      ⟨(36 * n + 25), by omega⟩, Or.inr ⟨7, by omega⟩⟩
  · -- j = 10: fixed Type II.
    rw [show p = 16380 * n + 12601 by omega]
    exact ⟨1, 26, 9, by decide, by omega, by decide,
      ⟨3, by omega⟩, Or.inl ⟨(126 * n + 97), by omega⟩⟩
  · -- j = 11: affine Type I.
    rw [show p = 16380 * n + 13861 by omega]
    exact ⟨26, (8694 * n + 7357), 69, by decide, by omega, by decide,
      ⟨(126 * n + 107), by omega⟩, Or.inr ⟨1, by omega⟩⟩
  · -- j = 12: affine Type I.
    rw [show p = 16380 * n + 15121 by omega]
    exact ⟨13, (2394 * n + 2210), 19, by decide, by omega, by decide,
      ⟨(126 * n + 117), by omega⟩, Or.inr ⟨2, by omega⟩⟩

private theorem decomposition_of_normalForm {p : ℕ} (hp : 0 < p) (hn : NormalForm p) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 5 * x * y * z = p * (y * z + x * z + x * y) := by
  obtain ⟨r, s, k, hr, hs, hk, ⟨h, hsum⟩, hd⟩ := hn
  have hh : 0 < h := by
    by_contra! hzero
    have : h = 0 := by omega
    simp [this] at hsum
    omega
  rcases hd with ⟨w, hw⟩ | ⟨w, hw⟩
  · have hwpos : 0 < w := Nat.pos_of_ne_zero (by
      intro hzero
      simp [hzero] at hw
      omega)
    refine ⟨w * r * s, p * w * h * r, p * w * h * s, by positivity, by positivity, by positivity, ?_⟩
    calc
      _ = (p * p * w * w * h * h * r * s) * (5 * r * s * w) := by ring
      _ = (p * p * w * w * h * h * r * s) * (p + k) := by rw [hw]
      _ = (p * p * w * w * h * r * s) * (p * h + k * h) := by ring
      _ = (p * p * w * w * h * r * s) * (p * h + (r + s)) := by rw [hsum]
      _ = _ := by ring
  · have hwpos : 0 < w := Nat.pos_of_ne_zero (by
      intro hzero
      simp [hzero] at hw)
    refine ⟨p * w * r * s, w * h * r, w * h * s, by positivity, by positivity, by positivity, ?_⟩
    calc
      _ = (p * w * w * h * h * r * s) * (5 * r * s * w) := by ring
      _ = (p * w * w * h * h * r * s) * (p * k + 1) := by rw [hw]
      _ = (p * w * w * h * r * s) * (p * (k * h) + h) := by ring
      _ = (p * w * w * h * r * s) * (p * (r + s) + h) := by rw [hsum]
      _ = _ := by ring

end SierpinskiThirteen

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R1_H2_R2.H2 := by
  intro p hp h180 hlarge _ _ h7 h13 _ _ _ _ _ _ _ _
  have h1260 : p % 1260 = 1 := by
    have tab : ∀ a : ℕ, a < 1260 → a % 180 = 1 → a % 7 = 1 → a = 1 := by
      decide +kernel
    exact tab _ (Nat.mod_lt _ (by decide))
      ((Nat.mod_mod_of_dvd p (by decide : 180 ∣ 1260)).trans h180)
      ((Nat.mod_mod_of_dvd p (by decide : 7 ∣ 1260)).trans h7)
  have h16380 : p % 16380 ≠ 1 := by
    intro h
    apply h13
    rw [← Nat.mod_mod_of_dvd p (by decide : 13 ∣ 16380), h]
  obtain ⟨x, y, z, hx, hy, hz, he⟩ :=
    SierpinskiThirteen.decomposition_of_normalForm hp.pos
      (SierpinskiThirteen.cover_16380 hp hlarge h1260 h16380)
  exact OMA.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R1.decomposition_of_identity hp.pos hx hy hz he
