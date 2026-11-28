import Mathlib.Data.Nat.ModEq

namespace SierpinskiFactorPairOrbit

private def orbit : List ℕ :=
  [1, 5, 12, 19, 23, 25, 27, 33, 60, 64, 73, 78, 89, 95, 115, 118, 125, 127,
    135, 136, 144, 157, 165, 166, 174, 176, 183, 186, 206, 212, 223, 228, 237,
    241, 268, 274, 276, 278, 282, 289, 296, 300]

private theorem orbit_closed : ∀ r ∈ orbit,
    (19 * r) % 301 ∈ orbit ∧ (23 * r) % 301 ∈ orbit := by
  decide

private theorem powers_mem_orbit (a b : ℕ) : (19 ^ a * 23 ^ b) % 301 ∈ orbit := by
  induction a with
  | zero =>
    simp only [pow_zero, one_mul]
    induction b with
    | zero => decide
    | succ b ih =>
      rw [pow_succ', Nat.mul_mod, show 23 % 301 = 23 by decide]
      exact (orbit_closed _ ih).2
  | succ a ih =>
    rw [pow_succ', mul_assoc, Nat.mul_mod, show 19 % 301 = 19 by decide]
    exact (orbit_closed _ ih).1

/-- The three terminal residues for the factor pair 19 and 23 are outside its power orbit. -/
theorem powers_not_mem_terminal (a b : ℕ) :
    (19 ^ a * 23 ^ b) % 99330 ∉ ([39139, 83029, 89959] : List ℕ) := by
  have excluded : ∀ r ∈ ([39139, 83029, 89959] : List ℕ), r % 301 ∉ orbit := by
    decide
  intro h
  apply excluded _ h
  rw [Nat.mod_mod_of_dvd _ (by decide : 301 ∣ 99330)]
  exact powers_mem_orbit a b

#print axioms powers_not_mem_terminal

end SierpinskiFactorPairOrbit
