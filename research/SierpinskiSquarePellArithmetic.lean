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

/-- An integral reciprocal transfer of the Pell factors gives positive denominators. -/
theorem denominators_of_square_pell_transfer {p q d v a b U V : ℕ}
    (hq : p + 4 = 5 * q ^ 2) (hd : v ^ 2 + 4 = 5 * d ^ 2) (hv : 0 < v)
    (ha : 0 < a) (hb : 0 < b)
    (hU : b * U = a * factorPlus q d v) (hV : a * V = b * factorMinus q d v)
    (hdivU : 5 * pellHead d v ∣ p + U) (hdivV : 5 * pellHead d v ∣ p + V) :
    let H := pellHead d v
    let r := (p + U) / (5 * H)
    let s := (p + V) / (5 * H)
    let x := p * r * s
    let y := H * r
    let z := H * s
    0 < x ∧ 0 < y ∧ 0 < z ∧ 5 * x * y * z = p * (y * z + x * z + x * y) := by
  have hdpos : 0 < d := by
    by_contra hn
    simp [Nat.eq_zero_of_not_pos hn] at hd
  exact denominators_of_factor_pair (by omega) (by unfold pellHead; positivity)
    ((product_of_transfer ha hb hU hV).trans (factorPlus_mul_factorMinus hq hd)) hdivU hdivV

/-- The progression stays in the residual class, with root one modulo 21 and modulo 5. -/
theorem pell_progression_residues {p t : ℕ} (h : p + 4 = 5 * (107207100 * t + 6404581) ^ 2) :
    p % 278460 = 1 ∧ (107207100 * t + 6404581) % 21 = 1 ∧
    (107207100 * t + 6404581) % 5 = 1 := by
  have hp : p = 278460 * (206373667500 * t ^ 2 + 24657636850 * t + 736526930) + 1 := by
    apply Nat.add_right_cancel (m := 4)
    rw [h]
    ring
  rw [hp]
  omega

/-- The transfer `Fplus / 49, 49 * Fminus` at `(d,v) = (5,11)` gives an explicit
triple on this progression. The two cofactor polynomials are positive at every index. -/
theorem denominators_of_pell_progression {p t : ℕ}
    (h : p + 4 = 5 * (107207100 * t + 6404581) ^ 2) :
    let r := 106617460950000 * t ^ 2 + 12738711807900 * t + 380507041433
    let s := 5224255586550000 * t ^ 2 + 624196391282100 * t + 18644815918507
    let x := p * r * s
    let y := 110 * r
    let z := 110 * s
    0 < x ∧ 0 < y ∧ 0 < z ∧ 5 * x * y * z = p * (y * z + x * z + x * y) := by
  let q := 107207100 * t + 6404581
  let r := 106617460950000 * t ^ 2 + 12738711807900 * t + 380507041433
  let s := 5224255586550000 * t ^ 2 + 624196391282100 * t + 18644815918507
  let U := 1172792070450000 * t ^ 2 + 140125937094000 * t + 4185583860349
  let V := 49 * factorMinus q 5 11
  have hp : p = 57466811452050000 * t ^ 2 + 6866165557251000 * t + 205093288927801 := by
    apply Nat.add_right_cancel (m := 4)
    rw [h]
    ring
  have hminus : factorMinus q 5 11 = 5 * (107207100 * t + 6404576) ^ 2 + 121 := by
    have hdiff : (q : ℤ) - 5 = ((107207100 * t + 6404576 : ℕ) : ℤ) := by
      push_cast [q]
      ring
    simp [factorMinus, hdiff]
  have hU : 49 * U = 1 * factorPlus q 5 11 := by
    dsimp [U, factorPlus, q]
    ring
  have hr : p + U = 550 * r := by
    rw [hp]
    dsimp [U, r]
    ring
  have hs : p + V = 550 * s := by
    dsimp [V]
    rw [hp, hminus]
    dsimp [s]
    ring
  have hresult := denominators_of_square_pell_transfer
    (q := q) (d := 5) (v := 11) (a := 1) (b := 49) (U := U) (V := V)
    h (by decide) (by decide) (by decide) (by decide) hU (by simp [V])
    (show 550 ∣ p + U from ⟨r, hr⟩) (show 550 ∣ p + V from ⟨s, hs⟩)
  change
    0 < p * ((p + U) / 550) * ((p + V) / 550) ∧
    0 < 110 * ((p + U) / 550) ∧ 0 < 110 * ((p + V) / 550) ∧ _ at hresult
  simpa only [hr, hs, Nat.mul_div_cancel_left _ (by decide : 0 < (550 : ℕ))] using hresult

#print axioms factorPlus_mul_factorMinus
#print axioms product_of_transfer
#print axioms denominators_of_cofactor_identity
#print axioms denominators_of_factor_pair
#print axioms denominators_of_square_pell_transfer
#print axioms pell_progression_residues
#print axioms denominators_of_pell_progression

end SierpinskiSquareCofactor
