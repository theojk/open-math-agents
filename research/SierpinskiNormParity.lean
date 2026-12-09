import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.Linarith

/-! A modulo-20 restriction on divisors of `p ^ 2 + 5 * n ^ 2`. -/

namespace SierpinskiNormParity

/-- A divisor coprime to `p` cannot be `19` modulo `20`. -/
theorem not_dvd_norm_of_mod_twenty_eq_nineteen {p n U : ℕ}
    (hU : U % 20 = 19) (hcop : p.Coprime U) : ¬ U ∣ p ^ 2 + 5 * n ^ 2 := by
  intro hdiv
  have hodd : Odd U := Nat.odd_iff.mpr (by omega)
  have hneg : jacobiSym (-5) U = -1 := by
    rw [jacobiSym.mod_right (-5) hodd]
    change jacobiSym (-5) (U % 20) = -1
    rw [hU]
    norm_num
  have hdivInt : (U : ℤ) ∣ (p : ℤ) ^ 2 + 5 * (n : ℤ) ^ 2 := by
    exact_mod_cast hdiv
  have hmod : (-5 * (n : ℤ) ^ 2) % (U : ℤ) = ((p : ℤ) ^ 2) % (U : ℤ) := by
    apply Int.modEq_iff_dvd.mpr
    convert hdivInt using 1
    ring
  have hgcd : (p : ℤ).gcd (U : ℤ) = 1 := by
    simpa [Int.gcd] using hcop
  have heq := jacobiSym.mod_left' hmod
  rw [jacobiSym.sq_one' hgcd, jacobiSym.mul_left, hneg, jacobiSym.pow_left] at heq
  nlinarith [sq_nonneg (jacobiSym (n : ℤ) U)]

/-- For `p` congruent to `1` modulo `20`, a coprime norm divisor `U` with
`5 * Y = p + U` forces `Y` to avoid multiples of four. -/
theorem four_not_dvd_of_five_mul_eq_add {p n U Y : ℕ}
    (hp : p % 20 = 1) (hcop : p.Coprime U) (hdiv : U ∣ p ^ 2 + 5 * n ^ 2)
    (hY : 5 * Y = p + U) : ¬ 4 ∣ Y := by
  intro hfour
  exact not_dvd_norm_of_mod_twenty_eq_nineteen (by omega) hcop hdiv

#print axioms not_dvd_norm_of_mod_twenty_eq_nineteen
#print axioms four_not_dvd_of_five_mul_eq_add

end SierpinskiNormParity
