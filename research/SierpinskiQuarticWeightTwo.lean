import SierpinskiNormPropagation
import SierpinskiPrimitiveHead
import SierpinskiPureHeadExample

/-! A quartic H2 prime missed by both weight-two divisor tests. -/

namespace SierpinskiQuarticWeightTwo

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

private theorem prime_4180156691 : Nat.Prime 4180156691 := by
  refine SierpinskiPureHeadExample.prime_of_lucas_certificate (2 : ZMod 4180156691)
    [2, 5, 17, 17, 101, 14321] (by decide) ?_ (by decide) (by decide)
  simp only [List.forall_mem_cons]
  norm_num

private theorem prime_270982194829354993258793347921 : Nat.Prime 270982194829354993258793347921 := by
  refine SierpinskiPureHeadExample.prime_of_lucas_certificate (23 : ZMod 270982194829354993258793347921)
    [2, 2, 2, 2, 3, 3, 3, 3, 5, 7, 7, 13, 13, 17, 17, 4180156691, 4180156691] (by decide) ?_ (by decide) (by decide)
  simp only [List.forall_mem_cons, prime_4180156691]
  norm_num

private theorem prime_2347338307 : Nat.Prime 2347338307 := by
  refine SierpinskiPureHeadExample.prime_of_lucas_certificate (2 : ZMod 2347338307)
    [2, 3, 53, 167, 44201] (by decide) ?_ (by decide) (by decide)
  simp only [List.forall_mem_cons]
  norm_num

private theorem prime_474486270700367 : Nat.Prime 474486270700367 := by
  refine SierpinskiPureHeadExample.prime_of_lucas_certificate (5 : ZMod 474486270700367)
    [2, 211, 479, 2347338307] (by decide) ?_ (by decide) (by decide)
  simp only [List.forall_mem_cons, prime_2347338307]
  norm_num

private theorem prime_5706499831 : Nat.Prime 5706499831 := by
  refine SierpinskiPureHeadExample.prime_of_lucas_certificate (3 : ZMod 5706499831)
    [2, 3, 5, 47, 83, 48761] (by decide) ?_ (by decide) (by decide)
  simp only [List.forall_mem_cons]
  norm_num

private theorem prime_57064998311 : Nat.Prime 57064998311 := by
  refine SierpinskiPureHeadExample.prime_of_lucas_certificate (23 : ZMod 57064998311)
    [2, 5, 5706499831] (by decide) ?_ (by decide) (by decide)
  simp only [List.forall_mem_cons, prime_5706499831]
  norm_num

private theorem prime_114129996623 : Nat.Prime 114129996623 := by
  refine SierpinskiPureHeadExample.prime_of_lucas_certificate (5 : ZMod 114129996623)
    [2, 57064998311] (by decide) ?_ (by decide) (by decide)
  simp only [List.forall_mem_cons, prime_57064998311]
  norm_num

private theorem prime_571106503101493 : Nat.Prime 571106503101493 := by
  refine SierpinskiPureHeadExample.prime_of_lucas_certificate (2 : ZMod 571106503101493)
    [2, 2, 3, 3, 139, 114129996623] (by decide) ?_ (by decide) (by decide)
  simp only [List.forall_mem_cons, prime_114129996623]
  norm_num

private theorem prime_4049047 : Nat.Prime 4049047 := by
  refine SierpinskiPureHeadExample.prime_of_lucas_certificate (3 : ZMod 4049047)
    [2, 3, 3, 224947] (by decide) ?_ (by decide) (by decide)
  simp only [List.forall_mem_cons]
  norm_num

private theorem prime_485994193 : Nat.Prime 485994193 := by
  refine SierpinskiPureHeadExample.prime_of_lucas_certificate (5 : ZMod 485994193)
    [2, 2, 2, 2, 3, 31, 326609] (by decide) ?_ (by decide) (by decide)
  simp only [List.forall_mem_cons]
  norm_num

private theorem prime_7775907089 : Nat.Prime 7775907089 := by
  refine SierpinskiPureHeadExample.prime_of_lucas_certificate (3 : ZMod 7775907089)
    [2, 2, 2, 2, 485994193] (by decide) ?_ (by decide) (by decide)
  simp only [List.forall_mem_cons, prime_485994193]
  norm_num

private theorem prime_233277212671 : Nat.Prime 233277212671 := by
  refine SierpinskiPureHeadExample.prime_of_lucas_certificate (6 : ZMod 233277212671)
    [2, 3, 5, 7775907089] (by decide) ?_ (by decide) (by decide)
  simp only [List.forall_mem_cons, prime_7775907089]
  norm_num

private theorem prime_1860377 : Nat.Prime 1860377 := by
  refine SierpinskiPureHeadExample.prime_of_lucas_certificate (3 : ZMod 1860377)
    [2, 2, 2, 7, 139, 239] (by decide) ?_ (by decide) (by decide)
  simp only [List.forall_mem_cons]
  norm_num

private theorem prime_23039209 : Nat.Prime 23039209 := by
  refine SierpinskiPureHeadExample.prime_of_lucas_certificate (17 : ZMod 23039209)
    [2, 2, 2, 3, 3, 3, 106663] (by decide) ?_ (by decide) (by decide)
  simp only [List.forall_mem_cons]
  norm_num

private theorem prime_85723229043587 : Nat.Prime 85723229043587 := by
  refine SierpinskiPureHeadExample.prime_of_lucas_certificate (2 : ZMod 85723229043587)
    [2, 1860377, 23039209] (by decide) ?_ (by decide) (by decide)
  simp only [List.forall_mem_cons, prime_1860377, prime_23039209]
  norm_num

private theorem prime_136616767233848427553 : Nat.Prime 136616767233848427553 := by
  refine SierpinskiPureHeadExample.prime_of_lucas_certificate (5 : ZMod 136616767233848427553)
    [2, 2, 2, 2, 2, 3, 13, 1277, 85723229043587] (by decide) ?_ (by decide) (by decide)
  simp only [List.forall_mem_cons, prime_85723229043587]
  norm_num

private theorem prime_5737904223821633957227 : Nat.Prime 5737904223821633957227 := by
  refine SierpinskiPureHeadExample.prime_of_lucas_certificate (3 : ZMod 5737904223821633957227)
    [2, 3, 7, 136616767233848427553] (by decide) ?_ (by decide) (by decide)
  simp only [List.forall_mem_cons, prime_136616767233848427553]
  norm_num

private theorem prime_22951616895286535828909 : Nat.Prime 22951616895286535828909 := by
  refine SierpinskiPureHeadExample.prime_of_lucas_certificate (2 : ZMod 22951616895286535828909)
    [2, 2, 5737904223821633957227] (by decide) ?_ (by decide) (by decide)
  simp only [List.forall_mem_cons, prime_5737904223821633957227]
  norm_num

private theorem prime_6996895117833746648123933475519494075249 : Nat.Prime 6996895117833746648123933475519494075249 := by
  refine SierpinskiPureHeadExample.prime_of_lucas_certificate (3 : ZMod 6996895117833746648123933475519494075249)
    [2, 2, 2, 2, 81677, 233277212671, 22951616895286535828909] (by decide) ?_ (by decide) (by decide)
  simp only [List.forall_mem_cons, prime_233277212671, prime_22951616895286535828909]
  norm_num

private theorem prime_15487160496488946102378470622973046523879972736223 : Nat.Prime 15487160496488946102378470622973046523879972736223 := by
  refine SierpinskiPureHeadExample.prime_of_lucas_certificate (5 : ZMod 15487160496488946102378470622973046523879972736223)
    [2, 7, 523, 302299, 6996895117833746648123933475519494075249] (by decide) ?_ (by decide) (by decide)
  simp only [List.forall_mem_cons, prime_6996895117833746648123933475519494075249]
  norm_num

def p : ℕ := 270982194829354993258793347921
def x : ℕ := 232801286435172
def z : ℤ := -124290

theorem h2_input :
    p.Prime ∧ p % 278460=1 ∧ 18001<p ∧ ¬ ((p+4)/5).Prime ∧
      (∀ d : ℕ, d ∣ (p+4)/5 → d%4 ≠ 3) := by
  have ha : (p+4)/5=x^2+1 := by decide
  have h5 : 5 ∣ (p+4)/5 := by decide
  refine ⟨prime_270982194829354993258793347921,by decide,by decide,?_,?_⟩
  · intro h
    rcases (Nat.dvd_prime h).mp h5 with h5 | h5 <;> revert h5 <;> decide
  · apply (SierpinskiPrimitiveHead.primitiveSum_iff_divisors (by decide : ((p+4)/5)%2=1)).mp
    exact ⟨x,1,Nat.coprime_one_right _,by simpa using ha⟩

theorem linear_miss : ∀ d : ℕ, d ∣ p+10 → d%5 ≠ 4 := by
  apply (SierpinskiWeightTwo.no_divisor_mod_four_iff (by decide : (p+10)%5=1)).mpr
  exact Or.inr ⟨1,474486270700367,571106503101493,by decide,
    fun d hd => by rw [Nat.dvd_one.mp hd],prime_474486270700367,prime_571106503101493,by decide,by decide⟩

theorem quadratic_miss : ∀ d : ℕ, d ∣ p^2+10 → d%5 ≠ 4 := by
  apply (SierpinskiWeightTwo.no_divisor_mod_four_iff (by decide : (p^2+10)%5=1)).mpr
  refine Or.inr ⟨1171,4049047,15487160496488946102378470622973046523879972736223,by decide,?_,
    prime_4049047,prime_15487160496488946102378470622973046523879972736223,by decide,by decide⟩
  intro d hd
  rcases (Nat.dvd_prime (by norm_num1 : Nat.Prime 1171)).mp hd with rfl | rfl <;> decide

theorem decomposition :
    let b := SierpinskiNormPropagation.beta z
    let g := SierpinskiNormPropagation.gamma z
    let a := 2*b*g
    let y := 2*(p:ℤ)*b
    let w := 2*(p:ℤ)*g
    0<a ∧ 0<y ∧ 0<w ∧ 5*a*y*w=(p:ℤ)*(a*y+a*w+y*w) := by
  have hp : SierpinskiNormPropagation.p z = (p:ℤ) := by decide
  simpa only [hp, add_comm, add_left_comm, add_assoc] using SierpinskiNormPropagation.cleared_triple z

#print axioms h2_input
#print axioms linear_miss
#print axioms quadratic_miss
#print axioms decomposition

end SierpinskiQuarticWeightTwo
