import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace SierpinskiNormProgression

/-- An exact congruence test in the parameter and determinant for the basic
progression. It also retains the full powers of primes common to N and 4t-3. -/
theorem progression_iff {N t e : ℤ} :
    (∃ p h : ℤ, p=1+5*N*h ∧ (4*t-3)*p=5*e^2+(t-2)*(5*t-6)) ↔
      N*(4*t-3) ∣ e^2+(t-2)^2-1 := by
  constructor
  · rintro ⟨p,h,rfl,hc⟩
    refine ⟨h,?_⟩
    linarith only [show 5*(e^2+(t-2)^2-1-N*(4*t-3)*h)=0 by linear_combination -hc]
  · rintro ⟨h,hh⟩
    exact ⟨_,h,rfl,by linear_combination -5*hh⟩

/-- Moving e by any multiple of the congruence modulus preserves solvability.
The new p can be read off without another square-root search. -/
theorem progression_family {N t e h : ℤ} (hh : e^2+(t-2)^2-1=N*(4*t-3)*h)
    (k : ℤ) :
    let L := N*(4*t-3)
    let E := e+k*L
    let P := 1+5*N*(h+2*k*e+k^2*L)
    (4*t-3)*P=5*E^2+(t-2)*(5*t-6) := by
  dsimp only
  linear_combination -5*hh

#print axioms progression_iff
#print axioms progression_family

end SierpinskiNormProgression
