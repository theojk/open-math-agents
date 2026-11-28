import SierpinskiPureHeadExample

/-! One certified H2 prime whose head is a product of two close primes.
The denominator formula comes from the balanced quartic family. -/

namespace SierpinskiBalancedQuarticExample

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private theorem prime_236167 : Nat.Prime 236167 := by
  refine SierpinskiPureHeadExample.prime_of_lucas_certificate (3 : ZMod 236167)
    [2, 3, 7, 5623] (by decide) ?_ (by decide) (by decide)
  simp only [List.forall_mem_cons]
  norm_num

private theorem prime_14473423 : Nat.Prime 14473423 := by
  refine SierpinskiPureHeadExample.prime_of_lucas_certificate (5 : ZMod 14473423)
    [2, 3, 3, 163, 4933] (by decide) ?_ (by decide) (by decide)
  simp only [List.forall_mem_cons]
  norm_num

private theorem prime_1066023271 : Nat.Prime 1066023271 := by
  refine SierpinskiPureHeadExample.prime_of_lucas_certificate (3 : ZMod 1066023271)
    [2, 3, 3, 5, 13, 13, 109, 643] (by decide) ?_ (by decide) (by decide)
  simp only [List.forall_mem_cons]
  norm_num

private theorem prime_1137091489 : Nat.Prime 1137091489 := by
  refine SierpinskiPureHeadExample.prime_of_lucas_certificate (11 : ZMod 1137091489)
    [2, 2, 2, 2, 2, 3, 13, 13, 109, 643] (by decide) ?_ (by decide) (by decide)
  simp only [List.forall_mem_cons]
  norm_num

private theorem prime_1292312909011 : Nat.Prime 1292312909011 := by
  refine SierpinskiPureHeadExample.prime_of_lucas_certificate (11 : ZMod 1292312909011)
    [2, 3, 5, 179, 1019, 236167] (by decide) ?_ (by decide) (by decide)
  simp only [List.forall_mem_cons, prime_236167]
  norm_num

private theorem prime_2698349354014969 : Nat.Prime 2698349354014969 := by
  refine SierpinskiPureHeadExample.prime_of_lucas_certificate (11 : ZMod 2698349354014969)
    [2, 2, 2, 3, 3, 29, 1292312909011] (by decide) ?_ (by decide) (by decide)
  simp only [List.forall_mem_cons, prime_1292312909011]
  norm_num

private theorem prime_7563915768154550881201 : Nat.Prime 7563915768154550881201 := by
  refine SierpinskiPureHeadExample.prime_of_lucas_certificate (13 : ZMod 7563915768154550881201)
    [2, 2, 2, 2, 3, 5, 5, 383, 14473423, 1137091489] (by decide) ?_ (by decide) (by decide)
  simp only [List.forall_mem_cons, prime_14473423, prime_1137091489]
  norm_num

private theorem prime_7563915769041482242657 : Nat.Prime 7563915769041482242657 := by
  refine SierpinskiPureHeadExample.prime_of_lucas_certificate (7 : ZMod 7563915769041482242657)
    [2, 2, 2, 2, 2, 3, 11, 11, 271, 613, 3677, 1066023271] (by decide) ?_ (by decide) (by decide)
  simp only [List.forall_mem_cons, prime_1066023271]
  norm_num

private theorem prime_286064108772228618143803925956509165307955281 : Nat.Prime 286064108772228618143803925956509165307955281 := by
  refine SierpinskiPureHeadExample.prime_of_lucas_certificate (31 : ZMod 286064108772228618143803925956509165307955281)
    [2, 2, 2, 2, 3, 3, 5, 7, 7, 13, 13, 17, 17, 151, 151, 2698349354014969, 2698349354014969] (by decide) ?_ (by decide) (by decide)
  simp only [List.forall_mem_cons, prime_2698349354014969]
  norm_num

theorem prime_example :
    let p : ℕ := 286064108772228618143803925956509165307955281
    let q : ℕ := 7563915768154550881201
    let Q : ℕ := 7563915769041482242657
    let x : ℕ := 7563915768598016561916
    let r : ℕ := 945489470963885650064
    let s : ℕ := 7563915769484947923424
    let h : ℕ := 837622329013567632
    let X := 8*r*s
    let Y := 8*h*r*p
    let Z := 8*h*s*p
    q.Prime ∧ Q.Prime ∧ p.Prime ∧ 9282 ∣ x ∧
      q < Q ∧ Q < 2*q ∧ q*Q=x^2+1 ∧ p=5*x^2+1 ∧ p%278460=1 ∧
      0<X ∧ 0<Y ∧ 0<Z ∧ 5*X*Y*Z=p*(X*Y+X*Z+Y*Z) := by
  exact ⟨prime_7563915768154550881201,prime_7563915769041482242657,prime_286064108772228618143803925956509165307955281,by decide⟩

#print axioms prime_example

end SierpinskiBalancedQuarticExample
