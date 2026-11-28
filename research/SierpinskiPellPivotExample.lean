import SierpinskiPureHeadExample

/-! A square-target Type II construction on the residual class n = 349 modulo 1247.
This input also passes the earlier positive divisor test at 4p + 1. -/

namespace SierpinskiPellPivotExample

set_option maxRecDepth 10000

private theorem prime_82003 : Nat.Prime 82003 := by
  refine SierpinskiPureHeadExample.prime_of_lucas_certificate (2 : ZMod 82003)
    [2, 3, 79, 173] (by decide) ?_ (by decide) (by decide)
  simp only [List.forall_mem_cons]
  norm_num

private theorem prime_26926169609 : Nat.Prime 26926169609 := by
  refine SierpinskiPureHeadExample.prime_of_lucas_certificate (3 : ZMod 26926169609)
    [2, 2, 2, 13, 53, 137, 181, 197] (by decide) ?_ (by decide) (by decide)
  simp only [List.forall_mem_cons]
  norm_num

private theorem prime_4151589381704585621 : Nat.Prime 4151589381704585621 := by
  refine SierpinskiPureHeadExample.prime_of_lucas_certificate (2 : ZMod 4151589381704585621)
    [2, 2, 5, 23, 37, 9059, 26926169609] (by decide) ?_ (by decide) (by decide)
  simp only [List.forall_mem_cons, prime_26926169609]
  norm_num

private theorem prime_103789734542614640521 : Nat.Prime 103789734542614640521 := by
  refine SierpinskiPureHeadExample.prime_of_lucas_certificate (46 : ZMod 103789734542614640521)
    [2, 2, 2, 3, 3, 3, 3, 5, 7, 11, 13, 17, 29, 41, 43, 449, 82003] (by decide) ?_ (by decide) (by decide)
  simp only [List.forall_mem_cons, prime_82003]
  norm_num

theorem diagonal_prime_pair :
    let p : ℕ := 103789734542614640521
    let Q : ℕ := 4151589381704585621
    let n : ℕ := 4969701670742
    let h : ℕ := 509386235
    let s : ℕ := 5189486727640118261
    let m := 20*h-1
    let X := 4*s
    let Y := 4*p*h
    let Z := p*h*s
    p.Prime ∧ Q.Prime ∧ p=25*Q-4 ∧ Q=133661+835380*n ∧ n%1247=349 ∧
      n%5≠1 ∧ n%125≠78 ∧ n%15125≠7492 ∧ n%11875≠7199 ∧
      p+5*4^2=m^2 ∧ 0<X ∧ 0<Y ∧ 0<Z ∧ ¬Q ∣ X*Y*Z ∧
      5*X*Y*Z=p*(X*Y+Y*Z+Z*X) ∧ 865363 ∣ (4*p+1)/5 ∧ 865363%4=3 := by
  exact ⟨prime_103789734542614640521,prime_4151589381704585621,by decide⟩

#print axioms diagonal_prime_pair

end SierpinskiPellPivotExample
