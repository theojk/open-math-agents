import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring.Basic
import Lean.Elab.Tactic.Omega

namespace SierpinskiResidueCover

-- This is the definition of SierpinskiPrimeNormalForm.NormalForm, restated
-- so that this file can be checked with only the lightweight imports above.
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

private theorem cover_1260 {p : ℕ} (hp : Nat.Prime p) (hlarge : 18001 < p)
    (hbase : p % 180 = 1) (hnext : p % 1260 ≠ 1) : NormalForm p := by
  let n := p / 180 / 7
  have hprog : p = 1260 * n + 180 * (p / 180 % 7) + 1 := by
    have h := progression (q := 7) hbase
    change p = 180 * (7 * n + p / 180 % 7) + 1 at h
    omega
  have hcases : p / 180 % 7 = 1 ∨ p / 180 % 7 = 2 ∨ p / 180 % 7 = 3 ∨
      p / 180 % 7 = 4 ∨ p / 180 % 7 = 5 ∨ p / 180 % 7 = 6 := by
    omega
  rcases hcases with hj | hj | hj | hj | hj | hj
  · -- j = 1: affine Type II.
    rw [show p = 1260 * n + 181 by omega]
    exact ⟨1, (84 * n + 13), 14, by decide, by omega, by decide,
      ⟨(6 * n + 1), by omega⟩, Or.inl ⟨3, by omega⟩⟩
  · -- j = 2: affine Type II.
    rw [show p = 1260 * n + 361 by omega]
    exact ⟨3, (84 * n + 25), 14, by decide, by omega, by decide,
      ⟨(6 * n + 2), by omega⟩, Or.inl ⟨1, by omega⟩⟩
  · -- j = 3: affine Type II.
    rw [show p = 1260 * n + 541 by omega]
    exact ⟨1, (252 * n + 111), 14, by decide, by omega, by decide,
      ⟨(18 * n + 8), by omega⟩, Or.inl ⟨1, by omega⟩⟩
  · -- j = 4: every term is divisible by 7.
    exact (not_prime_of_dvd (d := 7) (by omega) (by decide) (by omega) hp).elim
  · -- j = 5: fixed Type I.
    rw [show p = 1260 * n + 901 by omega]
    exact ⟨1, 7, 4, by decide, by omega, by decide,
      ⟨2, by omega⟩, Or.inr ⟨(144 * n + 103), by omega⟩⟩
  · -- j = 6: fixed Type II.
    rw [show p = 1260 * n + 1081 by omega]
    exact ⟨1, 7, 4, by decide, by omega, by decide,
      ⟨2, by omega⟩, Or.inl ⟨(36 * n + 31), by omega⟩⟩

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

private theorem cover_278460 {p : ℕ} (hp : Nat.Prime p) (hlarge : 18001 < p)
    (hbase : p % 16380 = 1) (hnext : p % 278460 ≠ 1) : NormalForm p := by
  let n := p / 16380 / 17
  have hprog : p = 278460 * n + 16380 * (p / 16380 % 17) + 1 := by
    have h := progression (q := 17) hbase
    change p = 16380 * (17 * n + p / 16380 % 17) + 1 at h
    omega
  have hcases :
      p / 16380 % 17 = 1 ∨ p / 16380 % 17 = 2 ∨
      p / 16380 % 17 = 3 ∨ p / 16380 % 17 = 4 ∨
      p / 16380 % 17 = 5 ∨ p / 16380 % 17 = 6 ∨
      p / 16380 % 17 = 7 ∨ p / 16380 % 17 = 8 ∨
      p / 16380 % 17 = 9 ∨ p / 16380 % 17 = 10 ∨
      p / 16380 % 17 = 11 ∨ p / 16380 % 17 = 12 ∨
      p / 16380 % 17 = 13 ∨ p / 16380 % 17 = 14 ∨
      p / 16380 % 17 = 15 ∨ p / 16380 % 17 = 16 := by
    omega
  rcases hcases with hj | hj | hj | hj | hj | hj | hj | hj | hj | hj | hj | hj | hj | hj | hj | hj
  · -- j = 1: affine Type II.
    rw [show p = 278460 * n + 16381 by omega]
    exact ⟨7, (7956 * n + 469), 34, by decide, by omega, by decide,
      ⟨(234 * n + 14), by omega⟩, Or.inl ⟨1, by omega⟩⟩
  · -- j = 2: affine Type I.
    rw [show p = 278460 * n + 32761 by omega]
    exact ⟨17, (96642 * n + 11370), 59, by decide, by omega, by decide,
      ⟨(1638 * n + 193), by omega⟩, Or.inr ⟨2, by omega⟩⟩
  · -- j = 3: affine Type II.
    rw [show p = 278460 * n + 49141 by omega]
    exact ⟨12, (4641 * n + 821), 119, by decide, by omega, by decide,
      ⟨(39 * n + 7), by omega⟩, Or.inl ⟨1, by omega⟩⟩
  · -- j = 4: affine Type I.
    rw [show p = 278460 * n + 65521 by omega]
    exact ⟨51, (1014468 * n + 238702), 929, by decide, by omega, by decide,
      ⟨(1092 * n + 257), by omega⟩, Or.inr ⟨1, by omega⟩⟩
  · -- j = 5: affine Type II.
    rw [show p = 278460 * n + 81901 by omega]
    exact ⟨1, (55692 * n + 16387), 34, by decide, by omega, by decide,
      ⟨(1638 * n + 482), by omega⟩, Or.inl ⟨1, by omega⟩⟩
  -- In the two quadratic certificates, r = (p + 34) / 35 and
  -- k = (35 * r ^ 2 + 1) / 34. The expanded s is k - r.
  · -- j = 6: quadratic Type I with k = r + s and quotient 7.
    rw [show p = 278460 * n + 98281 by omega]
    refine ⟨7956 * n + 2809, 65159640 * n ^ 2 + 46003464 * n + 8119745,
      65159640 * n ^ 2 + 46011420 * n + 8122554, by omega, by omega, by omega,
      ⟨1, by ring1⟩, Or.inr ⟨7, by ring1⟩⟩
  · -- j = 7: quadratic Type I with k = r + s and quotient 7.
    rw [show p = 278460 * n + 114661 by omega]
    refine ⟨7956 * n + 3277, 65159640 * n ^ 2 + 53669304 * n + 11051297,
      65159640 * n ^ 2 + 53677260 * n + 11054574, by omega, by omega, by omega,
      ⟨1, by ring1⟩, Or.inr ⟨7, by ring1⟩⟩
  · -- j = 8: affine Type I.
    rw [show p = 278460 * n + 131041 by omega]
    exact ⟨17, (163254 * n + 76826), 299, by decide, by omega, by decide,
      ⟨(546 * n + 257), by omega⟩, Or.inr ⟨6, by omega⟩⟩
  · -- j = 9: affine Type II.
    rw [show p = 278460 * n + 147421 by omega]
    exact ⟨2, (27846 * n + 14754), 119, by decide, by omega, by decide,
      ⟨(234 * n + 124), by omega⟩, Or.inl ⟨1, by omega⟩⟩
  · -- j = 10: affine Type I.
    rw [show p = 278460 * n + 163801 by omega]
    exact ⟨51, (15288 * n + 8993), 14, by decide, by omega, by decide,
      ⟨(1092 * n + 646), by omega⟩, Or.inr ⟨1, by omega⟩⟩
  · -- j = 11: fixed Type I.
    rw [show p = 278460 * n + 180181 by omega]
    exact ⟨1, 17, 9, by decide, by omega, by decide,
      ⟨2, by omega⟩, Or.inr ⟨(29484 * n + 19078), by omega⟩⟩
  · -- j = 12: affine Type I.
    rw [show p = 278460 * n + 196561 by omega]
    exact ⟨17, (15834 * n + 11177), 29, by decide, by omega, by decide,
      ⟨(546 * n + 386), by omega⟩, Or.inr ⟨6, by omega⟩⟩
  · -- j = 13: affine Type II.
    rw [show p = 278460 * n + 212941 by omega]
    exact ⟨1, (7956 * n + 6085), 34, by decide, by omega, by decide,
      ⟨(234 * n + 179), by omega⟩, Or.inl ⟨7, by omega⟩⟩
  · -- j = 14: fixed Type II.
    rw [show p = 278460 * n + 229321 by omega]
    exact ⟨1, 17, 9, by decide, by omega, by decide,
      ⟨2, by omega⟩, Or.inl ⟨(3276 * n + 2698), by omega⟩⟩
  · -- j = 15: every term is divisible by 17.
    exact (not_prime_of_dvd (d := 17) (by omega) (by decide) (by omega) hp).elim
  · -- j = 16: affine Type I.
    rw [show p = 278460 * n + 262081 by omega]
    exact ⟨17, (80262 * n + 75541), 49, by decide, by omega, by decide,
      ⟨(1638 * n + 1542), by omega⟩, Or.inr ⟨2, by omega⟩⟩

/-- The two residue tables cover primes in the class 1 modulo 180 outside
the class 1 modulo 16380. -/
theorem normalForm_of_prime {p : ℕ} (hp : Nat.Prime p) (hlarge : 18001 < p)
    (h180 : p % 180 = 1) (h16380 : p % 16380 ≠ 1) :
    ∃ r s k : ℕ, 0 < r ∧ 0 < s ∧ 0 < k ∧ k ∣ r + s ∧
      (5 * r * s ∣ p + k ∨ 5 * r * s ∣ p * k + 1) := by
  by_cases h1260 : p % 1260 = 1
  · exact cover_16380 hp hlarge h1260 h16380
  · exact cover_1260 hp hlarge h180 h1260

/-- The three residue tables cover primes in the class 1 modulo 180 outside
the class 1 modulo 278460. -/
theorem normalForm_of_prime_mod278460 {p : ℕ} (hp : Nat.Prime p) (hlarge : 18001 < p)
    (h180 : p % 180 = 1) (h278460 : p % 278460 ≠ 1) :
    ∃ r s k : ℕ, 0 < r ∧ 0 < s ∧ 0 < k ∧ k ∣ r + s ∧
      (5 * r * s ∣ p + k ∨ 5 * r * s ∣ p * k + 1) := by
  by_cases h16380 : p % 16380 = 1
  · exact cover_278460 hp hlarge h16380 h278460
  · exact normalForm_of_prime hp hlarge h180 h16380

#print axioms normalForm_of_prime
#print axioms normalForm_of_prime_mod278460

end SierpinskiResidueCover
