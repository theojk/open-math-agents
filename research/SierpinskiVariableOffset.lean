import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Ring.Basic

namespace SierpinskiVariableOffset

/-- The exact Type II divisor criterion with `r` and `w` fixed. -/
theorem typeII_iff_fixedDivisor {p r w : ℕ}
    (hp : 0 < p) (hr : 0 < r) (hw : 0 < w) :
    (∃ s k h : ℕ, 0 < s ∧ 0 < k ∧ 0 < h ∧
      r + s = k * h ∧ 5 * r * s * w = p + k) ↔
    ∃ f : ℕ, 0 < f ∧ f ∣ p + 5 * w * r ^ 2 ∧ 5 * w * r ∣ f + 1 := by
  let m := 5 * w * r
  have hmr : m * r = 5 * w * r ^ 2 := by dsimp [m]; ring1
  constructor
  · rintro ⟨s, k, h, _, _, hh, hsum, hsol⟩
    have hm : 5 ≤ m := by
      calc
        5 ≤ 5 * w := by simpa using Nat.mul_le_mul_left 5 hw
        _ ≤ m := by simpa [m] using Nat.mul_le_mul_left (5 * w) hr
    have hmh : 5 ≤ m * h := hm.trans (by simpa using Nat.mul_le_mul_left m hh)
    let f := m * h - 1
    have hf : f + 1 = m * h := by dsimp [f]; omega
    have hbalance : f * k + k = m * r + (p + k) := by
      calc
        _ = (f + 1) * k := by ring1
        _ = m * (k * h) := by rw [hf]; ring1
        _ = m * r + 5 * r * s * w := by rw [← hsum]; dsimp [m]; ring1
        _ = _ := by rw [hsol]
    rw [hmr] at hbalance
    exact ⟨f, by omega, ⟨k, by omega⟩, ⟨h, hf⟩⟩
  · rintro ⟨f, hf, ⟨k, hk⟩, ⟨h, hh⟩⟩
    change f + 1 = m * h at hh
    have hkpos : 0 < k := by
      by_contra hn
      simp [Nat.eq_zero_of_not_pos hn] at hk
      omega
    have hhpos : 0 < h := by
      by_contra hn
      simp [Nat.eq_zero_of_not_pos hn] at hh
    have hscaled : f * (k * h) = f * r + (h * p + r) := by
      calc
        _ = h * (f * k) := by ring1
        _ = h * p + (m * h) * r := by rw [← hk, ← hmr]; ring1
        _ = _ := by rw [← hh]; ring1
    have hlt : r < k * h := by
      by_contra hn
      have hle := Nat.mul_le_mul_left f (Nat.le_of_not_gt hn)
      omega
    let s := k * h - r
    have hsum : r + s = k * h := by dsimp [s]; omega
    have hbalance : m * r + 5 * r * s * w = p + 5 * w * r ^ 2 + k := by
      calc
        _ = m * (r + s) := by dsimp [m]; ring1
        _ = (m * h) * k := by rw [hsum]; ring1
        _ = f * k + k := by rw [← hh]; ring1
        _ = _ := by rw [← hk]
    rw [hmr] at hbalance
    exact ⟨s, k, h, by dsimp [s]; omega, hkpos, hhpos, hsum, by omega⟩

private theorem divisor_modFive {n q d a : ℕ}
    (hn : n % 5 = 1) (hq : q ∣ n) (hd : d ∣ n / q) (hdmod : d % 5 ≠ 1)
    (ha : a ∣ q) (hamod : a % 5 = 2) (hthree : 3 ∣ q) :
    ∃ f : ℕ, f ∣ n ∧ f % 5 = 4 := by
  have hprod := Nat.mul_div_cancel' hq
  have hdfull : d ∣ n := by
    rw [← hprod]
    exact Nat.dvd_mul_left_of_dvd hd q
  have hd0 : d % 5 ≠ 0 := by
    intro hz
    have hz' := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero hz) hdfull)
    omega
  have useFactor (b : ℕ) (hb : b ∣ q) (hbmod : (b * d) % 5 = 4) :
      ∃ f : ℕ, f ∣ n ∧ f % 5 = 4 := by
    refine ⟨b * d, ?_, hbmod⟩
    rw [← hprod]
    exact Nat.mul_dvd_mul hb hd
  have hres : d % 5 = 2 ∨ d % 5 = 3 ∨ d % 5 = 4 := by omega
  rcases hres with h2 | h3 | h4
  · exact useFactor a ha (by rw [Nat.mul_mod, hamod, h2])
  · exact useFactor 3 hthree (by rw [Nat.mul_mod, h3])
  · exact ⟨d, hdfull, h4⟩

/-- A divisor of `(p + 5) / 6` outside residue 1 modulo 5 gives a Type II
witness with `r = w = 1`. -/
theorem typeII_r1_of_mod278460 {p d : ℕ}
    (hpmod : p % 278460 = 1)
    (hd : d ∣ (p + 5) / 6) (hdmod : d % 5 ≠ 1) :
    ∃ s k h : ℕ, 0 < s ∧ 0 < k ∧ 0 < h ∧
      1 + s = k * h ∧ 5 * s = p + k := by
  obtain ⟨f, hf, hfmod⟩ :=
    divisor_modFive (a := 2) (by omega) (by omega) hd hdmod
      (by decide) (by decide) (by decide)
  have hpos : 0 < f := by omega
  have hdiv : 5 ∣ f + 1 := by omega
  simpa using (typeII_iff_fixedDivisor (p := p) (r := 1) (w := 1)
    (by omega) (by decide) (by decide)).2 ⟨f, hpos, by simpa using hf, by simpa using hdiv⟩

/-- A divisor of `(p + 20) / 21` outside residue 1 modulo 5 gives a Type II
witness with `r = 2` and `w = 1`. -/
theorem typeII_r2_of_mod278460 {p d : ℕ}
    (hpmod : p % 278460 = 1)
    (hd : d ∣ (p + 20) / 21) (hdmod : d % 5 ≠ 1) :
    ∃ s k h : ℕ, 0 < s ∧ 0 < k ∧ 0 < h ∧
      2 + s = k * h ∧ 10 * s = p + k := by
  obtain ⟨f, hf, hfmod⟩ :=
    divisor_modFive (a := 7) (by omega) (by omega) hd hdmod
      (by decide) (by decide) (by decide)
  have hpos : 0 < f := by omega
  have hodd : f % 2 ≠ 0 := by
    intro hz
    have hz' := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero hz) hf)
    omega
  have hdiv : 10 ∣ f + 1 := by omega
  simpa using (typeII_iff_fixedDivisor (p := p) (r := 2) (w := 1)
    (by omega) (by decide) (by decide)).2 ⟨f, hpos, by simpa using hf, by simpa using hdiv⟩

#print axioms typeII_iff_fixedDivisor
#print axioms typeII_r1_of_mod278460
#print axioms typeII_r2_of_mod278460

end SierpinskiVariableOffset
