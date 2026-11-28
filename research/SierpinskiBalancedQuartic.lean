import SierpinskiFiveCofactor
import Mathlib.Tactic

/-! A balanced quartic family with head qQ = x² + 1 and p = 5x² + 1.
The Type II denominators have the same gap 10159 throughout the family. -/

namespace SierpinskiBalancedQuartic

/-- Put u = 4v + 27. These eight parameter classes give an integral
factorization of the shifted first denominator and the ratio sum. -/
def classes : List ℕ := [56403638, 256302281, 268282487, 328410863, 340391069, 540289712, 597218003, 612398294]

private def poly (a b c v : ℕ) := (a*v+b)*v+c

private theorem lift_dvd {a b c v d : ℕ} (hd : d ∣ 612922947)
    (h : d ∣ poly a b c (v%612922947)) : d ∣ poly a b c v := by
  have hv := (Nat.mod_modEq v 612922947).of_dvd hd
  have he := (((hv.mul_left a).add_right b).mul hv).add_right c
  exact Nat.dvd_of_mod_eq_zero (he.symm.trans (show poly a b c (v%612922947) ≡ 0 [MOD d]
    from Nat.dvd_iff_mod_eq_zero.mp h))

private theorem admissible {v : ℕ} (hv : v%612922947 ∈ classes) :
    13 ∣ poly 1 7 44 v ∧ 132067 ∣ poly 9 271 2476 v ∧ 60333 ∣ poly 2 40 179 v := by
  have table : ∀ i ∈ classes, 13 ∣ poly 1 7 44 i ∧
      132067 ∣ poly 9 271 2476 i ∧ 60333 ∣ poly 2 40 179 i := by decide
  obtain ⟨a,b,c⟩ := table _ hv
  exact ⟨lift_dvd (by decide) a, lift_dvd (by decide) b, lift_dvd (by decide) c⟩

theorem family (v : ℕ) (hv : v%612922947 ∈ classes) :
    ∃ q Q x r s h : ℕ, 26*q=(4*v+27)^2+1 ∧ 26*Q=(4*v+53)^2+1 ∧
      x=q+(4*v+27) ∧ q*Q=x^2+1 ∧ 9282 ∣ x ∧
      0<r ∧ 0<s ∧ r+s=10159*h ∧ 8*r*s=x^2+2032 ∧
      SierpinskiFiveCofactor.NormalForm (5*x^2+1) := by
  obtain ⟨⟨r,hr⟩, ⟨h,hh⟩, ⟨t,ht⟩⟩ := admissible hv
  unfold poly at hr hh ht
  let q := 8*r+4*v+1
  let Q := 8*r+12*v+81
  let x := 8*r+8*v+28
  let s := 8*r+16*v+160
  have h0 : 0<r := by omega
  have h1 : 0<s := by dsimp [s]; positivity
  have hsum : r+s=10159*h := by dsimp [s]; nlinarith only [hr,hh]
  have hprod : 8*r*s=x^2+2032 := by dsimp [x,s]; nlinarith only [hr]
  refine ⟨q,Q,x,r,s,h,?_,?_,?_,?_,⟨2*t,?_⟩,h0,h1,hsum,hprod,?_⟩
  · dsimp [q]; nlinarith only [hr]
  · dsimp [Q]; nlinarith only [hr]
  · dsimp [x,q]; ring
  · dsimp [q,Q,x]; nlinarith only [hr]
  · dsimp [x]; nlinarith only [hr,ht]
  · exact ⟨r,s,10159,h0,h1,by decide,⟨h,hsum⟩,Or.inl ⟨8,by nlinarith only [hprod]⟩⟩

#print axioms family

end SierpinskiBalancedQuartic
