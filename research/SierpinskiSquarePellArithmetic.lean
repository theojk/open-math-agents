import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Arithmetic for square cofactors with a head from `v ^ 2 + 4 = 5 * d ^ 2`. -/

namespace SierpinskiSquareCofactor

def pellHead (d v : ℕ) : ℕ := 2 * d * v

def factorPlus (q d v : ℕ) : ℕ := 5 * (q + d) ^ 2 + v ^ 2

/-- Take the absolute value of the integer difference so either ordering works. -/
def factorMinus (q d v : ℕ) : ℕ := 5 * ((q : ℤ) - d).natAbs ^ 2 + v ^ 2

theorem factorPlus_mul_factorMinus {p q d v : ℕ}
    (hq : p + 4 = 5 * q ^ 2) (hd : v ^ 2 + 4 = 5 * d ^ 2) :
    factorPlus q d v * factorMinus q d v = p ^ 2 + 5 * pellHead d v ^ 2 := by
  have hq' : (p : ℤ) + 4 = 5 * (q : ℤ) ^ 2 := by exact_mod_cast hq
  have hd' : (v : ℤ) ^ 2 + 4 = 5 * (d : ℤ) ^ 2 := by exact_mod_cast hd
  have hreal : (v : ℤ) ^ 2 + 5 * ((q : ℤ) ^ 2 - (d : ℤ) ^ 2) = p := by
    linear_combination hd' - hq'
  have habs : (((((q : ℤ) - d).natAbs) ^ 2 : ℕ) : ℤ) = ((q : ℤ) - d) ^ 2 := by
    simpa only [pow_two] using (Int.natAbs_mul_self (a := (q : ℤ) - d))
  apply Int.ofNat_inj.mp
  push_cast [factorPlus, factorMinus, pellHead, habs]
  calc
    _ = ((v : ℤ) ^ 2 + 5 * ((q : ℤ) ^ 2 - (d : ℤ) ^ 2)) ^ 2 +
        5 * (2 * (d : ℤ) * v) ^ 2 := by ring
    _ = _ := by rw [hreal]

/-- Reciprocal scaling preserves the product when both transfers are integral. -/
theorem product_of_transfer {A B a b U V : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hU : b * U = a * A) (hV : a * V = b * B) : U * V = A * B := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos ha hb)
  calc
    (a * b) * (U * V) = (b * U) * (a * V) := by ring
    _ = (a * b) * (A * B) := by rw [hU, hV]; ring

/-- The positive denominators associated with the cofactor equation. -/
theorem denominators_of_cofactor_identity {p H r s : ℕ}
    (hp : 0 < p) (hH : 0 < H) (hr : 0 < r) (hs : 0 < s)
    (h : 5 * H * r * s = p * (r + s) + H) :
    let x := p * r * s
    let y := H * r
    let z := H * s
    0 < x ∧ 0 < y ∧ 0 < z ∧ 5 * x * y * z = p * (y * z + x * z + x * y) := by
  dsimp
  refine ⟨by positivity, by positivity, by positivity, ?_⟩
  calc
    _ = (p * H * r * s) * (5 * H * r * s) := by ring
    _ = (p * H * r * s) * (p * (r + s) + H) := by rw [h]
    _ = _ := by ring

/-- Two factors in the prescribed congruence class give the three explicit denominators. -/
theorem denominators_of_factor_pair {p H U V : ℕ} (hp : 0 < p) (hH : 0 < H)
    (hprod : U * V = p ^ 2 + 5 * H ^ 2)
    (hU : 5 * H ∣ p + U) (hV : 5 * H ∣ p + V) :
    let r := (p + U) / (5 * H)
    let s := (p + V) / (5 * H)
    let x := p * r * s
    let y := H * r
    let z := H * s
    0 < x ∧ 0 < y ∧ 0 < z ∧ 5 * x * y * z = p * (y * z + x * z + x * y) := by
  let m := 5 * H
  let r := (p + U) / m
  let s := (p + V) / m
  have hm : 0 < m := by dsimp [m]; positivity
  have hr : 0 < r := Nat.div_pos (Nat.le_of_dvd (Nat.add_pos_left hp U) hU) hm
  have hs : 0 < s := Nat.div_pos (Nat.le_of_dvd (Nat.add_pos_left hp V) hV) hm
  have hrEq : m * r = p + U := Nat.mul_div_cancel' hU
  have hsEq : m * s = p + V := Nat.mul_div_cancel' hV
  have hbalance : m * (5 * H * r * s) + p ^ 2 = m * (p * (r + s) + H) + p ^ 2 := by
    calc
      _ = (m * r) * (m * s) + p ^ 2 := by dsimp [m]; ring
      _ = U * V + p * ((p + U) + (p + V)) := by rw [hrEq, hsEq]; ring
      _ = _ := by rw [hprod, ← hrEq, ← hsEq]; dsimp [m]; ring
  exact denominators_of_cofactor_identity hp hH hr hs
    (Nat.eq_of_mul_eq_mul_left hm (Nat.add_right_cancel hbalance))

#print axioms factorPlus_mul_factorMinus
#print axioms product_of_transfer
#print axioms denominators_of_cofactor_identity
#print axioms denominators_of_factor_pair

end SierpinskiSquareCofactor
