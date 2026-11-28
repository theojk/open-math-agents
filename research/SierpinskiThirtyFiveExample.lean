import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Linarith

namespace SierpinskiThirtyFiveExample

/-- This H2 prime meets the small-parameter theorem's local hypotheses.
It has ordered primitive pairs with t=35 and lies outside the quadratic family. -/
theorem at_cutoff :
    let p : ℕ := 26732161
    let x : ℕ := 2172
    let y : ℕ := 793
    let u : ℕ := 4348
    let v : ℕ := 1575
    let A := x^2+y^2
    p.Prime ∧ p%278460=1 ∧ ¬ 7 ∣ (p+20)/21 ∧ ¬ A.Prime ∧
      x.Coprime y ∧ u.Coprime v ∧ y≤x ∧ v≤u ∧ p+4=5*A ∧ 4*A=u^2+v^2+3 ∧
      (2*A-(x*u+y*v))=35 ∧ ¬ ∃ z : ℤ, (p:ℤ)=5*z^2+1 := by
  dsimp only
  refine ⟨by norm_num1,by decide,by decide,(by change ¬ Nat.Prime (1493*3581); rw [Nat.prime_mul_iff]; norm_num),by decide,by decide,by decide,by decide,
    by decide,by decide,by decide,?_⟩
  rintro ⟨z,hz⟩
  have he : z^2=(5346432:ℤ) := by omega
  have hn : z.natAbs^2=5346432 := by simpa using congrArg Int.natAbs he
  by_cases hb : z.natAbs ≤ 2312
  · have h := Nat.pow_le_pow_left hb 2
    omega
  · have h := Nat.pow_le_pow_left (show 2313≤z.natAbs by omega) 2
    omega

/-- For this pair the canonical even neighbour has no divisor 4 modulo five. -/
theorem neighbour_has_no_offset :
    let m : ℕ := 26462206
    m=2*13231103 ∧ 13231103 % 5=3 ∧ ∀ f : ℕ, f ∣ m → f%5≠4 := by
  refine ⟨by decide, by decide, ?_⟩
  intro f hf
  obtain ⟨a,b,ha,hb,he⟩ := Nat.dvd_mul.mp (show f ∣ 2*13231103 from hf)
  have hprime : Nat.Prime 13231103 := by norm_num1
  rcases (Nat.dvd_prime Nat.prime_two).mp ha with rfl | rfl <;>
    rcases (Nat.dvd_prime hprime).mp hb with rfl | rfl <;> rw [← he] <;> decide

theorem neighbour_value :
    let A : ℤ := 5346433
    let e : ℤ := 2172*1575-793*4348
    5*(A+(4*35-3)-2*|e|)-4=26462206 := by decide

theorem decomposition :
    let p : ℕ := 26732161
    let a : ℕ := 5346435
    let b : ℕ := 10208744964290
    let c : ℕ := 2183215655326152246
    0<a ∧ 0<b ∧ 0<c ∧ 5*a*b*c=p*(a*b+a*c+b*c) := by decide

#print axioms at_cutoff
#print axioms neighbour_has_no_offset
#print axioms decomposition

end SierpinskiThirtyFiveExample
