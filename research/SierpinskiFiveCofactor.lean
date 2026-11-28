import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring.Basic
import Lean.Elab.Tactic.Omega

/-! Explicit normal forms in the residual class `p % 278460 = 1`
when `25 ∣ p + 4`. -/

namespace SierpinskiFiveCofactor

-- The definition from SierpinskiPrimeNormalForm, as in SierpinskiResidueCover.
abbrev NormalForm (p : ℕ) : Prop :=
  ∃ r s k : ℕ, 0 < r ∧ 0 < s ∧ 0 < k ∧ k ∣ r + s ∧
    (5 * r * s ∣ p + k ∨ 5 * r * s ∣ p * k + 1)

private theorem cover_mod3_zero (u : ℕ) :
    NormalForm (556921 + 1392300 * (3 * u)) := by
  -- Here 54 * k = 5 * r ^ 2 + 1 and r + s = 5 * k.
  let r := 22279 + 167076 * u
  let k := 45958689 + 689312260 * u + 2584665720 * u ^ 2
  let s := 229771166 + 3446394224 * u + 12923328600 * u ^ 2
  refine ⟨r, s, k, by dsimp [r]; omega, by dsimp [s]; omega,
    by dsimp [k]; omega, ⟨5, by dsimp [r, s, k]; ring1⟩, Or.inr ⟨1, ?_⟩⟩
  dsimp [r, s, k]
  ring1

private theorem cover_mod3_one (u : ℕ) :
    NormalForm (556921 + 1392300 * (3 * u + 1)) := by
  exact ⟨5, 77971 + 167076 * u, 54, by decide, by omega, by decide,
    ⟨1444 + 3094 * u, by ring1⟩, Or.inl ⟨1, by ring1⟩⟩

private theorem cover_mod5_zero (u : ℕ) :
    NormalForm (556921 + 1392300 * (5 * u)) := by
  exact ⟨25, 42326 + 529074 * u, 19, by decide, by omega, by decide,
    ⟨2229 + 27846 * u, by ring1⟩, Or.inr ⟨2, by ring1⟩⟩

private theorem cover_mod5_one (u : ℕ) :
    NormalForm (556921 + 1392300 * (5 * u + 1)) := by
  exact ⟨15, 1008397 + 3601416 * u, 194, by decide, by omega, by decide,
    ⟨5198 + 18564 * u, by ring1⟩, Or.inr ⟨5, by ring1⟩⟩

private theorem cover_mod5_three (u : ℕ) :
    NormalForm (556921 + 1392300 * (5 * u + 3)) := by
  exact ⟨50, 1322314 + 1944579 * u, 419, by decide, by omega, by decide,
    ⟨3156 + 4641 * u, by ring1⟩, Or.inr ⟨6, by ring1⟩⟩

private theorem cover_mod5_four (u : ℕ) :
    NormalForm (556921 + 1392300 * (5 * u + 4)) := by
  exact ⟨325, 15434055 + 17538696 * u, 4094, by decide, by omega, by decide,
    ⟨3770 + 4284 * u, by ring1⟩, Or.inr ⟨1, by ring1⟩⟩

private theorem progression {p : ℕ} (hbase : p % 278460 = 1)
    (h25 : 25 ∣ p + 4) : ∃ n : ℕ, p = 556921 + 1392300 * n := by
  have hp : p = 278460 * (p / 278460) + 1 := by
    simpa [hbase, Nat.add_comm] using (Nat.mod_add_div p 278460).symm
  obtain ⟨q, hq⟩ := h25
  have hindex : p / 278460 % 5 = 2 := by omega
  exact ⟨p / 278460 / 5, by omega⟩

private theorem cover_mod3 (n : ℕ) :
    NormalForm (556921 + 1392300 * n) ∨ n % 3 = 2 := by
  have hcases : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hcases with h | h | h
  · left
    rw [show n = 3 * (n / 3) by omega]
    exact cover_mod3_zero (n / 3)
  · left
    rw [show n = 3 * (n / 3) + 1 by omega]
    exact cover_mod3_one (n / 3)
  · exact Or.inr h

private theorem cover_mod5 (n : ℕ) :
    NormalForm (556921 + 1392300 * n) ∨ n % 5 = 2 := by
  have hcases : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
  rcases hcases with h | h | h | h | h
  · left
    rw [show n = 5 * (n / 5) by omega]
    exact cover_mod5_zero (n / 5)
  · left
    rw [show n = 5 * (n / 5) + 1 by omega]
    exact cover_mod5_one (n / 5)
  · exact Or.inr h
  · left
    rw [show n = 5 * (n / 5) + 3 by omega]
    exact cover_mod5_three (n / 5)
  · left
    rw [show n = 5 * (n / 5) + 4 by omega]
    exact cover_mod5_four (n / 5)

/-- The six templates cover all but the index class 2 modulo 15. -/
theorem normalForm_of_dvd25_add_four {p : ℕ} (hbase : p % 278460 = 1)
    (h25 : 25 ∣ p + 4) (hresidue : p % 20884500 ≠ 3341521) : NormalForm p := by
  obtain ⟨n, rfl⟩ := progression hbase h25
  rcases cover_mod3 n with h | h3
  · exact h
  rcases cover_mod5 n with h | h5
  · exact h
  have h15 : n % 15 = 2 := by omega
  exact (hresidue (by omega)).elim

private theorem residues_of_exceptional_class {p : ℕ} (h : p % 20884500 = 3341521) :
    p % 125 = 21 ∧ p % 27 = 1 := by
  constructor
  · rw [← Nat.mod_mod_of_dvd p (by decide : 125 ∣ 20884500), h]
  · rw [← Nat.mod_mod_of_dvd p (by decide : 27 ∣ 20884500), h]

/-- A value in this subcase without a normal form must satisfy both congruences. -/
theorem counterexample_residues {p : ℕ} (hbase : p % 278460 = 1)
    (h25 : 25 ∣ p + 4) (hn : ¬ NormalForm p) : p % 125 = 21 ∧ p % 27 = 1 := by
  have hresidue : p % 20884500 = 3341521 := by
    by_cases h : p % 20884500 = 3341521
    · exact h
    · exact (hn (normalForm_of_dvd25_add_four hbase h25 h)).elim
  exact residues_of_exceptional_class hresidue

/-- Every residual value with `125 ∣ p + 4` has a normal form. -/
theorem normalForm_of_dvd125_add_four {p : ℕ} (hbase : p % 278460 = 1)
    (h125 : 125 ∣ p + 4) : NormalForm p := by
  have h25 : 25 ∣ p + 4 := dvd_trans (by decide : 25 ∣ 125) h125
  apply normalForm_of_dvd25_add_four hbase h25
  intro hresidue
  have hp125 := (residues_of_exceptional_class hresidue).1
  have hmod : (p + 4) % 125 = 25 := by rw [Nat.add_mod, hp125]
  have hzero := Nat.dvd_iff_mod_eq_zero.mp h125
  rw [hmod] at hzero
  exact (by decide : (25 : ℕ) ≠ 0) hzero

#print axioms normalForm_of_dvd25_add_four
#print axioms counterexample_residues
#print axioms normalForm_of_dvd125_add_four

end SierpinskiFiveCofactor
