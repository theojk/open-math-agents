import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace SierpinskiNeighborDivisor

/-- Every divisor of the square is a product of nested divisors of the pivot. -/
theorem square_dvd_iff_nested {a d : ℕ} :
    d ∣ a^2 ↔ ∃ v r : ℕ, v ∣ a ∧ r ∣ v ∧ d=v*r := by
  constructor
  · intro hd
    obtain ⟨u,v,hu,hv,he⟩ := Nat.dvd_mul.mp (show d ∣ a*a by simpa [pow_two] using hd)
    refine ⟨u.lcm v,u.gcd v,Nat.lcm_dvd hu hv,(Nat.gcd_dvd_left u v).trans (Nat.dvd_lcm_left u v),?_⟩
    rw [← he,mul_comm (u.lcm v),Nat.gcd_mul_lcm]
  · rintro ⟨v,r,hv,hr,rfl⟩
    exact (pow_two a).symm ▸ Nat.mul_dvd_mul hv (hr.trans hv)

/-- The second fixed-denominator target can be searched using only divisors
of the pivot and their own divisors. -/
theorem test_iff {a f : ℕ} :
    (∃ d : ℕ, d ∣ a^2 ∧ f ∣ 5*d+1) ↔
      ∃ v r : ℕ, v ∣ a ∧ r ∣ v ∧ f ∣ 5*v*r+1 := by
  constructor
  · rintro ⟨d,hd,hf⟩
    obtain ⟨v,r,hv,hr,rfl⟩ := square_dvd_iff_nested.mp hd
    exact ⟨v,r,hv,hr,by simpa [mul_assoc] using hf⟩
  · rintro ⟨v,r,hv,hr,hf⟩
    exact ⟨v*r,square_dvd_iff_nested.mpr ⟨v,r,hv,hr,rfl⟩,by simpa [mul_assoc] using hf⟩

/-- From an offset f, a divisor v of a=(n+f)/5 and r dividing v, construct
the remaining denominators. The equations allow composite n as well. -/
theorem split {n f a v r : ℕ} (hn : 0<n) (hf : 0<f) (hnum : n+f=5*a)
    (hv : v ∣ a) (hr : r ∣ v) (hmod : f ∣ 5*v*r+1) :
    ∃ y z : ℕ, 0<y ∧ 0<z ∧ 5*a*y*z=n*(a*y+a*z+y*z) := by
  obtain ⟨h,hv⟩ := hv
  obtain ⟨w,hr⟩ := hr
  obtain ⟨k,hmod⟩ := hmod
  have ha : 0<a := by omega
  have hvpos : 0<v := Nat.pos_of_dvd_of_pos ⟨h,hv⟩ ha
  have hrpos : 0<r := Nat.pos_of_dvd_of_pos ⟨w,hr⟩ hvpos
  have hwpos : 0<w := Nat.pos_of_dvd_of_pos (hr ▸ Nat.dvd_mul_left w r) hvpos
  have hhpos : 0<h := Nat.pos_of_dvd_of_pos (hv ▸ Nat.dvd_mul_left h v) ha
  have heq : f*(h*k)=f*r+(n*r+h) := calc
    _ = h*(f*k) := by ring
    _ = h*(5*v*r+1) := by rw [hmod]
    _ = (5*a)*r+h := by rw [hv]; ring
    _ = _ := by rw [← hnum]; ring
  have hlt : r < h*k := by
    apply Nat.lt_of_mul_lt_mul_left (a := f)
    rw [heq]
    omega
  let s := h*k-r
  have hs : 0<s := by dsimp [s]; omega
  have hsum : r+s=h*k := by dsimp [s]; omega
  have hp : 5*v*s=n*k+1 := by
    apply Nat.add_left_cancel (n := 5*v*r)
    calc
      _ = 5*v*(r+s) := by ring
      _ = (5*a)*k := by rw [hsum,hv]; ring
      _ = n*k+f*k := by rw [← hnum]; ring
      _ = _ := by rw [← hmod]; ring
  refine ⟨w*h*s,n*v*s,Nat.mul_pos (Nat.mul_pos hwpos hhpos) hs,
    Nat.mul_pos (Nat.mul_pos hn hvpos) hs,?_⟩
  calc
    _ = (n*v*h*(w*h*s))*(5*v*s) := by rw [hv]; ring
    _ = (n*v*h*(w*h*s))*(n*k+1) := by rw [hp]
    _ = n*(v*h*(w*h*s)+n*v*s*w*h*(h*k)) := by ring
    _ = _ := by rw [← hsum,hv,hr]; ring

/-- Both pairs of coordinates, the descent formula and the two values of 5A-4
for the twelve-test prime. -/
theorem twelve_test_neighbor :
    let x : ℤ := 195952510
    let y : ℤ := 93021189
    let u : ℤ := 385341391
    let v : ℤ := 199282020
    let A := x^2+y^2
    let q := 2*x-u
    let r := 2*y-v
    let B := (x+r)^2+(y-q)^2
    4*A-3=u^2+v^2 ∧ 4*B-3=(u+2*r)^2+(v-2*q)^2 ∧ B<A ∧
      B=A+q^2+r^2-2*|x*v-y*u| ∧
      5*A-4=235251638891369101 ∧ 5*B-4=204294509069695116 := by decide

/-- A divisor from the explicit even neighbour gives the offset of this
solution for a prime surviving the twelve quotient tests. -/
theorem twelve_test_example :
    let n : ℕ := 235251638891369101
    let m : ℕ := 204294509069695116
    let a := (n+74)/5
    74 ∣ m/2 ∧ ∃ y z : ℕ, 0<y ∧ 0<z ∧ 5*a*y*z=n*(a*y+a*z+y*z) := by
  exact ⟨by decide, split (f:=74) (v:=2483795) (r:=1) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)⟩

#print axioms square_dvd_iff_nested
#print axioms split
#print axioms twelve_test_example

end SierpinskiNeighborDivisor
