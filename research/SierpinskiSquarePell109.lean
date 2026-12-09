import SierpinskiSquarePellArithmetic
import SierpinskiPrimeNormalForm
import Mathlib.Data.Nat.ModEq

/-! The fixed factor `U = 109` at `H = 110` in the residual class. -/

namespace SierpinskiSquareCofactor

open SierpinskiEgyptianFractionConjecture (HasSierpinskiDecomposition)

/-- The divisibility conditions for `U = 109` hold at exactly two index residues. -/
theorem fixed109_index_iff (t : ℕ) :
    (550 ∣ 1 + 278460 * t + 109 ∧ 109 ∣ (1 + 278460 * t) ^ 2 + 60500) ↔
      t % 5995 = 3894 ∨ t % 5995 = 4334 := by
  have hlinear : (550 ∣ 1 + 278460 * t + 109) ↔ t % 55 = 44 := by
    omega
  have hquadratic : (109 ∣ (1 + 278460 * t) ^ 2 + 60500) ↔
      t % 109 = 79 ∨ t % 109 = 83 := by
    have hpmod : 1 + 278460 * t ≡ 1 + 74 * (t % 109) [MOD 109] := by
      change (1 + 278460 * t) % 109 = (1 + 74 * (t % 109)) % 109
      omega
    have hpoly := (hpmod.pow 2).add_right 60500
    change ((1 + 278460 * t) ^ 2 + 60500) % 109 =
      ((1 + 74 * (t % 109)) ^ 2 + 60500) % 109 at hpoly
    rw [Nat.dvd_iff_mod_eq_zero, hpoly]
    have hroots : ∀ a : Fin 109, (((1 + 74 * a.val) ^ 2 + 60500) % 109 = 0) ↔
        a.val = 79 ∨ a.val = 83 := by decide
    exact hroots ⟨t % 109, Nat.mod_lt _ (by decide)⟩
  have hcrt (r : ℕ) (hr : r < 5995) :
      (t % 55 = r % 55 ∧ t % 109 = r % 109) ↔ t % 5995 = r := by
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt hr] using
      Nat.modEq_and_modEq_iff_modEq_mul (a := t) (b := r) (by decide : Nat.Coprime 55 109)
  rw [hlinear, hquadratic, and_or_left]
  exact (hcrt 3894 (by decide)).or (hcrt 4334 (by decide))

/-- Every index in either class gives a three-term decomposition. -/
theorem decomposition_of_fixed109_residue {t : ℕ}
    (ht : t % 5995 = 3894 ∨ t % 5995 = 4334) :
    HasSierpinskiDecomposition (1 + 278460 * t) := by
  let p := 1 + 278460 * t
  have hp : 0 < p := by dsimp [p]; positivity
  obtain ⟨hU, hd⟩ : 550 ∣ p + 109 ∧ 109 ∣ p ^ 2 + 60500 := (fixed109_index_iff t).mpr ht
  obtain ⟨V, hprod⟩ := hd
  have hV : 550 ∣ p + V := by
    apply (by decide : Nat.Coprime 550 109).dvd_of_dvd_mul_left
    rw [show 109 * (p + V) = p * (p + 109) + 550 * 110 by
      calc
        _ = 109 * p + 109 * V := by ring
        _ = _ := by rw [← hprod]; ring]
    exact dvd_add (dvd_mul_of_dvd_right hU p) (dvd_mul_right 550 110)
  apply (SierpinskiPrimeNormalForm.hasSierpinskiDecomposition_iff_decomposition hp).mpr
  exact ⟨_, _, _, denominators_of_factor_pair (H := 110) hp (by decide) hprod.symm hU hV⟩

theorem decomposition_248162731656841 : HasSierpinskiDecomposition 248162731656841 :=
  decomposition_of_fixed109_residue (t := 891197054) (by decide)

#print axioms fixed109_index_iff
#print axioms decomposition_of_fixed109_residue
#print axioms decomposition_248162731656841

end SierpinskiSquareCofactor
