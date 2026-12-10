import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! Claude's square-head identity and the divisor 719 progression. -/

namespace SierpinskiSquareHead719

/-- Polynomial identity underlying the construction for arbitrary integer parameters. -/
theorem identity (u f e b : ℤ) :
    f^2 * (5*u^2-4) + 5*(f*b+e)*(f*u+e) + (4*f^2-5*e^2) =
      5*f*(u+b)*(f*u+e) := by ring

/-- The polynomial denominators are positive integers throughout u = 172560t + 172321. -/
theorem split (t p : ℕ) (hp : 0 < p)
    (heq : p+4 = 5*(172560*t+172321)^2) :
    let a := 3*(172560*t+172321)+2
    let x := 57520*(t+1)*a
    let y := 144*p*(t+1)
    let z := 32355*p*(t+1)*a
    0 < x ∧ 0 < y ∧ 0 < z ∧ 5*x*y*z = p*(x*y+x*z+y*z) := by
  intro a x y z
  refine ⟨by dsimp [x,a]; positivity, by dsimp [y]; positivity,
    by dsimp [z,a]; positivity, ?_⟩
  have he : 5*(172560*t+172321)^2 =
      (148884768000*t^2+297357117600*t+148472635201)+4 := by ring
  have hp' : p=148884768000*t^2+297357117600*t+148472635201 := by omega
  dsimp [x,y,z,a]
  rw [hp']
  ring

#print axioms identity
#print axioms split

end SierpinskiSquareHead719
