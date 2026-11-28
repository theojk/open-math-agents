import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring.Basic
import Lean.Elab.Tactic.Omega

/-! Explicit denominators for factorizations of the H2 cofactor.
The identities work for any positive p, including composite p. -/

namespace SierpinskiHeadFactors

/-- If A=ab and j divides b+1, a single congruence gives explicit additional
denominators y and pj*y at M=a(b+1). -/
theorem split_of_cofactor_divisor {p a b j : ℕ} (hp : 0 < p) (ha : 0 < a)
    (hhead : p + 4 = 5 * a * b) (hj : j ∣ b + 1)
    (hres : 4 * (b + 1) * j ≡ 1 [MOD 5 * a + 4]) :
    let M := a * (b + 1)
    ∃ y : ℕ, 0 < y ∧ 0 < p * j * y ∧
      5 * M * y * (p * j * y) = p * (M * y + M * (p * j * y) + y * (p * j * y)) := by
  dsimp only
  let k := 5 * a + 4
  obtain ⟨h, hh⟩ := hj
  have hpos : 0 < h := by by_contra! hz; simp [show h = 0 by omega] at hh
  have hjpos : 0 < j := by by_contra! hz; simp [show j = 0 by omega] at hh
  have htotal : p + 4 * (b + 1) = k * b := by
    dsimp [k]
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_one]
    omega
  have hzero : p * j + 4 * (b + 1) * j ≡ 0 [MOD k] := by
    rw [← Nat.add_mul, htotal, Nat.mul_assoc]
    exact (Nat.dvd_mul_right k _).modEq_zero_nat
  have hdiv : k ∣ p * j + 1 :=
    Nat.modEq_zero_iff_dvd.mp (((Nat.ModEq.refl (p * j)).add hres).symm.trans hzero)
  obtain ⟨w, hw⟩ := hdiv
  have hwpos : 0 < w := by by_contra! hz; simp [show w = 0 by omega] at hw
  let M := a * (b + 1)
  let y := a * h * w
  have hy : 0 < y := Nat.mul_pos (Nat.mul_pos ha hpos) hwpos
  have hM : 5 * M = p + k := by
    dsimp [M, k]
    rw [← Nat.mul_assoc, Nat.mul_add, Nat.mul_one]
    omega
  have hky : k * (p * j * y) = p * M * (p * j + 1) := by
    change k * (p * j * (a * h * w)) = p * (a * (b + 1)) * (p * j + 1)
    rw [hh, hw]
    ring1
  refine ⟨y, hy, Nat.mul_pos (Nat.mul_pos hp hjpos) hy, ?_⟩
  change 5 * M * y * (p * j * y) = p * (M * y + M * (p * j * y) + y * (p * j * y))
  calc
    _ = p * (y * (p * j * y)) + y * (k * (p * j * y)) := by rw [hM]; ring1
    _ = _ := by rw [hky]; ring1

/-- In particular j=b+1 works when the offset divides (2b+1)(2b+3). -/
theorem split_of_two_linear_factors {p a b : ℕ} (hp : 0 < p) (ha : 0 < a)
    (hhead : p + 4 = 5 * a * b) (h : 5 * a + 4 ∣ (2 * b + 1) * (2 * b + 3)) :
    let M := a * (b + 1)
    ∃ y : ℕ, 0 < y ∧ 0 < p * (b + 1) * y ∧
      5 * M * y * (p * (b + 1) * y) =
        p * (M * y + M * (p * (b + 1) * y) + y * (p * (b + 1) * y)) := by
  apply split_of_cofactor_divisor hp ha hhead (dvd_refl _)
  have he : 4 * (b + 1) * (b + 1) = 1 + (2 * b + 1) * (2 * b + 3) := by ring1
  rw [he]
  simpa using (Nat.ModEq.refl 1).add h.modEq_zero_nat

/-- For a square head with a=b this particular construction always fails. -/
theorem square_head_excluded {a j : ℕ} (ha : 0 < a) (hj : j ∣ a + 1) :
    ¬ 4 * (a + 1) * j ≡ 1 [MOD 5 * a + 4] := by
  intro h
  let k := 5 * a + 4
  have hh : 5 * (4 * (a + 1) * j) ≡ 5 [MOD k] := by
    simpa using h.mul_left 5
  have he : 5 * (4 * (a + 1) * j) = 4 * j + k * (4 * j) := by dsimp [k]; ring1
  rw [he, Nat.add_modulus_mul_modEq_iff] at hh
  have hjle := Nat.le_of_dvd (by omega : 0 < a + 1) hj
  change 4 * j % (5 * a + 4) = 5 % (5 * a + 4) at hh
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hh
  omega

/-- At this H2 example the cofactor is 41 times 2242879841, both 1 modulo
20. The first denominator is 41*(2242879841+1) and the offset is 209. -/
theorem example_decomposition :
    let p := 459790367401
    let M := 91958073522
    let y := 202303523493629426107
    let z := 208626428393876387568948893801183692370694
    p % 278460 = 1 ∧ (p + 4) / 5 = 41 * 2242879841 ∧
      209 ∣ (2 * 2242879841 + 1) * (2 * 2242879841 + 3) ∧
      5 * M * y * z = p * (M * y + M * z + y * z) := by decide +kernel

#print axioms split_of_cofactor_divisor
#print axioms split_of_two_linear_factors
#print axioms square_head_excluded
#print axioms example_decomposition

end SierpinskiHeadFactors
