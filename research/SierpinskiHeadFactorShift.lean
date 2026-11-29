import SierpinskiPrimeNormalForm
import Mathlib.Data.Nat.ModEq

/-!
The constructive head-factor shift from `SierpinskiAdaptive42.md` (709262b).
The identities apply to any natural `p` with the stated factorization.
-/

namespace SierpinskiHeadFactorShift

open SierpinskiEgyptianFractionConjecture (HasSierpinskiDecomposition)
open SierpinskiPrimeNormalForm (Decomposition hasSierpinskiDecomposition_iff_decomposition)

private theorem p_pos {p a b : ℕ} (hhead : p + 4 = 5 * a * b) : 0 < p := by
  rw [Nat.mul_assoc] at hhead
  omega

private theorem five_mul_shift {p a b c : ℕ} (hc : 0 < c)
    (hhead : p + 4 = 5 * a * b) :
    5 * a * (b + c) = p + (a + ((5 * c - 1) * a + 4)) := by
  have hcoeff : (5 * c - 1) + 1 = 5 * c := by omega
  calc
    _ = 5 * a * b + 5 * c * a := by ring
    _ = p + (((5 * c - 1) + 1) * a + 4) := by rw [hcoeff, ← hhead]; ac_rfl
    _ = _ := by ring

/-- The shift gives Type II with ratios `a, s`, offset `a + s`, and ratio-sum
multiplier `1`. The first denominator is `a * (b + c)`. -/
theorem typeII_of_dvd_shift {p a b c : ℕ} (hc : 0 < c)
    (hhead : p + 4 = 5 * a * b) (hdiv : (5 * c - 1) * a + 4 ∣ b + c) :
    let s := (5 * c - 1) * a + 4
    let w := (b + c) / s
    0 < w ∧ w * a * s = a * (b + c) ∧ 5 * w * a * s = p + (a + s) := by
  dsimp only
  let s := (5 * c - 1) * a + 4
  let w := (b + c) / s
  have hws : w * s = b + c := Nat.div_mul_cancel hdiv
  have hw : 0 < w := Nat.pos_of_mul_pos_right (show 0 < w * s by rw [hws]; omega)
  have hx : w * a * s = a * (b + c) := by rw [Nat.mul_comm w a, Nat.mul_assoc, hws]
  refine ⟨hw, hx, ?_⟩
  calc
    _ = 5 * (w * a * s) := by ring
    _ = p + (a + s) := by rw [hx, ← Nat.mul_assoc]; exact five_mul_shift hc hhead

/-- The three explicit positive denominators obtained from the shifted head. -/
theorem decomposition_of_dvd_shift {p a b c : ℕ} (hc : 0 < c)
    (hhead : p + 4 = 5 * a * b) (hdiv : (5 * c - 1) * a + 4 ∣ b + c) :
    let s := (5 * c - 1) * a + 4
    let w := (b + c) / s
    let x := a * (b + c)
    let y := p * w * a
    let z := p * w * s
    0 < x ∧ 0 < y ∧ 0 < z ∧ Decomposition p x y z := by
  let s := (5 * c - 1) * a + 4
  let w := (b + c) / s
  have hp := p_pos hhead
  have ha : 0 < a := Nat.pos_of_ne_zero (by rintro rfl; simp at hhead)
  have hs : 0 < s := by dsimp [s]; omega
  obtain ⟨hw, hx, he⟩ : 0 < w ∧ w * a * s = a * (b + c) ∧
      5 * w * a * s = p + (a + s) := typeII_of_dvd_shift hc hhead hdiv
  change 0 < a * (b + c) ∧ 0 < p * w * a ∧ 0 < p * w * s ∧
    Decomposition p (a * (b + c)) (p * w * a) (p * w * s)
  rw [← hx]
  refine ⟨by positivity, by positivity, by positivity, ?_⟩
  unfold Decomposition
  calc
    _ = (p * w * a) * (p * w * s) * (5 * w * a * s) := by ring
    _ = (p * w * a) * (p * w * s) * (p + (a + s)) := by rw [he]
    _ = _ := by ring

/-- A divisor of the shifted cofactor gives a decomposition of `5 / p`. -/
theorem hasSierpinskiDecomposition_of_dvd_shift {p a b c : ℕ} (hc : 0 < c)
    (hhead : p + 4 = 5 * a * b) (hdiv : (5 * c - 1) * a + 4 ∣ b + c) :
    HasSierpinskiDecomposition p := by
  apply (hasSierpinskiDecomposition_iff_decomposition (p_pos hhead)).mpr
  exact ⟨_, _, _, decomposition_of_dvd_shift hc hhead hdiv⟩

/-- At shift four, the divisor is `19 * a + 4` and the first denominator
is `a * (b + 4)`. -/
theorem hasSierpinskiDecomposition_of_dvd_add_four {p a b : ℕ}
    (hhead : p + 4 = 5 * a * b) (hdiv : 19 * a + 4 ∣ b + 4) :
    HasSierpinskiDecomposition p :=
  hasSierpinskiDecomposition_of_dvd_shift (c := 4) (by decide) hhead hdiv

/-- Under coprimality the shift-four test can be applied to `p + a`. -/
theorem dvd_add_four_iff_dvd_add_head {p a b : ℕ} (hhead : p + 4 = 5 * a * b)
    (hcop : (19 * a + 4).Coprime (5 * a)) :
    (19 * a + 4 ∣ b + 4) ↔ (19 * a + 4 ∣ p + a) := by
  calc
    (19 * a + 4 ∣ b + 4) ↔ (19 * a + 4 ∣ (5 * a) * (b + 4)) := hcop.dvd_mul_left.symm
    _ ↔ (19 * a + 4 ∣ p + a) := by
      rw [show 5 * a * (b + 4) = p + a + (19 * a + 4) by
        simpa only [Nat.add_assoc] using five_mul_shift (c := 4) (by decide) hhead]
      exact (Nat.dvd_add_iff_left (dvd_refl _)).symm

/-- The same test as a congruence for `p`. -/
theorem dvd_add_four_iff_modEq {p a b : ℕ} (hhead : p + 4 = 5 * a * b)
    (hcop : (19 * a + 4).Coprime (5 * a)) :
    (19 * a + 4 ∣ b + 4) ↔ p ≡ 18 * a + 4 [MOD 19 * a + 4] := by
  have hz : 18 * a + 4 + a ≡ 0 [MOD 19 * a + 4] := by
    rw [show 18 * a + 4 + a = 19 * a + 4 by omega]
    exact (dvd_refl _).modEq_zero_nat
  rw [dvd_add_four_iff_dvd_add_head hhead hcop, ← Nat.modEq_zero_iff_dvd]
  constructor
  · intro h
    exact Nat.ModEq.add_right_cancel' a (h.trans hz.symm)
  · intro h
    exact (h.add_right a).trans hz

/-- A shift-four congruence on `p` suffices once the head factor and
coprimality are known. -/
theorem hasSierpinskiDecomposition_of_modEq {p a b : ℕ} (hhead : p + 4 = 5 * a * b)
    (hcop : (19 * a + 4).Coprime (5 * a))
    (hres : p ≡ 18 * a + 4 [MOD 19 * a + 4]) : HasSierpinskiDecomposition p :=
  hasSierpinskiDecomposition_of_dvd_add_four hhead ((dvd_add_four_iff_modEq hhead hcop).mpr hres)

#print axioms typeII_of_dvd_shift
#print axioms decomposition_of_dvd_shift
#print axioms hasSierpinskiDecomposition_of_dvd_shift
#print axioms hasSierpinskiDecomposition_of_dvd_add_four
#print axioms dvd_add_four_iff_dvd_add_head
#print axioms dvd_add_four_iff_modEq
#print axioms hasSierpinskiDecomposition_of_modEq

end SierpinskiHeadFactorShift
