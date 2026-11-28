import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace SierpinskiNormParameter

/-- Sort both nonnegative pairs with their larger coordinate first. The dot product
then yields a strictly smaller positive parameter and a representation by a conic. -/
theorem smaller_parameter {p A x y u v : ℤ} (hA : 1 < A) (hx : 0 ≤ y) (hxy : y ≤ x)
    (hu : 0 ≤ v) (huv : v ≤ u) (hX : A = x^2+y^2) (hU : 4*A-3 = u^2+v^2)
    (hp : p+4=5*A) :
    let t := 2*A-(x*u+y*v)
    let e := x*v-y*u
    0 < t ∧ t < A ∧ A*(4*t-3) = t^2+e^2 ∧
      (4*t-3)*p=5*e^2+(t-2)*(5*t-6) ∧ 4*t-3=(2*x-u)^2+(2*y-v)^2 := by
  let b := x*u+y*v
  let e := x*v-y*u
  have hx0 := hx.trans hxy
  have hu0 := hu.trans huv
  have hb : 0 ≤ b := add_nonneg (mul_nonneg hx0 hu0) (mul_nonneg hx hu)
  have hcross : x*v+y*u ≤ b := by
    dsimp [b]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr huv)]
  have hepos : e ≤ b := by dsimp [e]; linarith only [hcross, mul_nonneg hx hu0]
  have heneg : -e ≤ b := by dsimp [e]; linarith only [hcross, mul_nonneg hx0 hu]
  have he2 : e^2 ≤ b^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hepos) (show 0 ≤ b+e by linarith only [heneg])]
  have hnorm : b^2+e^2=A*(4*A-3) := by
    calc
      _ = (x^2+y^2)*(u^2+v^2) := by dsimp [b,e]; ring
      _ = _ := by rw [← hX, ← hU]
  have ha0 : 0 < A := by omega
  have hleft : A < b := by
    by_contra! hf
    have h1 := mul_self_le_mul_self hb hf
    have h2 := mul_pos ha0 (show 0 < 2*A-3 by omega)
    nlinarith only [h1, h2, he2, hnorm]
  have hright : b < 2*A := by
    by_contra! hf
    have h1 := mul_self_le_mul_self (show 0 ≤ 2*A by omega) hf
    nlinarith only [h1, hnorm, sq_nonneg e, ha0]
  change 0 < 2*A-b ∧ 2*A-b < A ∧ A*(4*(2*A-b)-3)=(2*A-b)^2+e^2 ∧
    (4*(2*A-b)-3)*p=5*e^2+(2*A-b-2)*(5*(2*A-b)-6) ∧
      4*(2*A-b)-3=(2*x-u)^2+(2*y-v)^2
  refine ⟨by omega, by omega, ?_, ?_, ?_⟩
  · linear_combination -hnorm
  · linear_combination (4*(2*A-b)-3)*hp - 5*hnorm
  · dsimp [b]
    linear_combination 4*hX+hU

/-- Trying the smaller parameter two would make the original denominator a square. -/
theorem parameter_two {p e : ℤ} (h : (4*2-3)*p=5*e^2+(2-2)*(5*2-6)) : p=e^2 := by
  linarith only [h]

#print axioms smaller_parameter

end SierpinskiNormParameter
