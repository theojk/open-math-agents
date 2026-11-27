import Mathlib.Data.Nat.Prime.Basic
import Lean.Elab.Tactic.Omega

namespace SierpinskiSmallOffsets

private theorem divisor_mod_five {m d : ℕ} (hd : 0 < d) (hdm : d ∣ m)
    (hprimes : ∀ q, Nat.Prime q → q ∣ m → q % 5 = 1) : d % 5 = 1 := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases hone : d = 1
    · simp [hone]
    obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hone
    have hqmod := hprimes q hq (dvd_trans hqd hdm)
    obtain ⟨e, he⟩ := hqd
    have hepos : 0 < e := by
      by_contra! h
      have : e = 0 := by omega
      simp [he, this] at hd
    have helt : e < d := by
      calc
        e = 1 * e := (Nat.one_mul e).symm
        _ < q * e := Nat.mul_lt_mul_of_pos_right hq.one_lt hepos
        _ = d := he.symm
    have hem : e ∣ m := dvd_trans (he.symm ▸ Nat.dvd_mul_left e q) hdm
    rw [he, Nat.mul_mod, hqmod, ih e helt hepos hem]

private theorem residue_four_iff {r m : ℕ} (hr : r = 2 ∨ r = 3) (hm : m % 5 = 1) :
    (∃ d : ℕ, 0 < d ∧ d ∣ r * m ∧ d % 5 = 4) ↔
      ∃ q : ℕ, Nat.Prime q ∧ q ∣ m ∧ q % 5 ≠ 1 := by
  constructor
  · rintro ⟨d, hd, hdm, hdmod⟩
    by_contra! hprimes
    obtain ⟨a, b, ha, hb, rfl⟩ := Nat.dvd_mul.mp hdm
    have hbpos : 0 < b := by
      by_contra! h
      have : b = 0 := by omega
      simp [this] at hd
    have hbmod := divisor_mod_five hbpos hb hprimes
    have hrprime : Nat.Prime r := by
      rcases hr with rfl | rfl
      · exact Nat.prime_two
      · exact Nat.prime_three
    rcases (Nat.dvd_prime hrprime).mp ha with rfl | rfl
    · simp [hbmod] at hdmod
    · rw [Nat.mul_mod, hbmod] at hdmod
      rcases hr with rfl | rfl <;> contradiction
  · rintro ⟨q, _, hqm, hqmod⟩
    obtain ⟨e, he⟩ := show ∃ e, m = q * e from hqm
    have hproduct : (q % 5 * (e % 5)) % 5 = 1 := by
      simpa only [he, Nat.mul_mod q e 5] using hm
    have hqzero : q % 5 ≠ 0 := by
      intro h
      simp [h] at hproduct
    have hwitness (d : ℕ) (hd : d ∣ r * m) (hdmod : d % 5 = 4) :
        ∃ d : ℕ, 0 < d ∧ d ∣ r * m ∧ d % 5 = 4 :=
      ⟨d, by omega, hd, hdmod⟩
    by_cases hfour : q % 5 = 4
    · exact hwitness q (Nat.dvd_mul_left_of_dvd hqm r) hfour
    have hpair : (q % 5 = 2 ∧ e % 5 = 3) ∨ (q % 5 = 3 ∧ e % 5 = 2) := by
      have hcases : q % 5 = 2 ∨ q % 5 = 3 := by omega
      rcases hcases with h | h <;> rw [h] at hproduct <;> omega
    have htwo : q % 5 = r ∨ e % 5 = r := by omega
    rcases htwo with h | h
    · apply hwitness (r * q) (Nat.mul_dvd_mul_left r hqm)
      rw [Nat.mul_mod, h]
      rcases hr with rfl | rfl <;> rfl
    · have hem : e ∣ m := he.symm ▸ Nat.dvd_mul_left e q
      apply hwitness (r * e) (Nat.mul_dvd_mul_left r hem)
      rw [Nat.mul_mod, h]
      rcases hr with rfl | rfl <;> rfl

theorem add_one_iff (p : ℕ) (hp : p % 180 = 1) :
    (∃ d : ℕ, 0 < d ∧ d ∣ p + 1 ∧ 5 ∣ d + 1) ↔
      ∃ q : ℕ, Nat.Prime q ∧ q ∣ (p + 1) / 2 ∧ q % 5 ≠ 1 := by
  have hfactor : p + 1 = 2 * ((p + 1) / 2) := by omega
  have hm : ((p + 1) / 2) % 5 = 1 := by omega
  rw [← residue_four_iff (Or.inl rfl) hm]
  constructor <;> rintro ⟨d, hd, hdiv, hmod⟩
  · exact ⟨d, hd, hfactor ▸ hdiv, by omega⟩
  · exact ⟨d, hd, hfactor.symm ▸ hdiv, by omega⟩

theorem add_two_iff (p : ℕ) (hp : p % 180 = 1) :
    (∃ d : ℕ, 0 < d ∧ d ∣ p + 2 ∧ 10 ∣ d + 1) ↔
      ∃ q : ℕ, Nat.Prime q ∧ q ∣ (p + 2) / 3 ∧ q % 5 ≠ 1 := by
  have hfactor : p + 2 = 3 * ((p + 2) / 3) := by omega
  have hm : ((p + 2) / 3) % 5 = 1 := by omega
  rw [← residue_four_iff (Or.inr rfl) hm]
  constructor <;> rintro ⟨d, hd, hdiv, hmod⟩
  · exact ⟨d, hd, hfactor ▸ hdiv, by omega⟩
  · have hdvd : d ∣ p + 2 := hfactor.symm ▸ hdiv
    obtain ⟨e, he⟩ := hdvd
    have hodd : d % 2 = 1 := by
      have hproduct : (d % 2 * (e % 2)) % 2 = 1 := by
        rw [← Nat.mul_mod, ← he]
        omega
      by_contra! h
      have : d % 2 = 0 := by omega
      simp [this] at hproduct
    exact ⟨d, hd, ⟨e, he⟩, by omega⟩

end SierpinskiSmallOffsets

#print axioms SierpinskiSmallOffsets.add_one_iff
#print axioms SierpinskiSmallOffsets.add_two_iff
