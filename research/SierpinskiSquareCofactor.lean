import SierpinskiPrimeNormalForm
import SierpinskiSquarePellArithmetic

/-!
For `p + 4 = 5 * x ^ 2`, the product of `5 * (x - 1) ^ 2 + 1` and
`5 * (x + 1) ^ 2 + 1` is `p ^ 2 + 20`.
If `x % 21 = 8`, the minus factor is divisible by 3 and the plus factor by 7.
If `x % 21 = 13`, the divisibilities reverse. Multiplying the factor divisible
by 7 by `3 / 7` and the other by `7 / 3` gives `10 * r - p` and
`10 * s - p` respectively. The proofs below check the resulting polynomial
identities directly and use the rational conversion in `SierpinskiPrimeNormalForm`.
The Pell extension uses the same denominator formula at `H = 2 * d * v`.
-/

namespace SierpinskiSquareCofactor

open SierpinskiEgyptianFractionConjecture (HasSierpinskiDecomposition)

private theorem decomposition_of_square_cofactor_identity {p r s : ℕ}
    (hp : 0 < p) (hr : 0 < r) (hs : 0 < s) (h : 10 * r * s = p * (r + s) + 2) :
    HasSierpinskiDecomposition p := by
  apply (SierpinskiPrimeNormalForm.hasSierpinskiDecomposition_iff_decomposition hp).mpr
  exact ⟨p * r * s, 2 * r, 2 * s, denominators_of_cofactor_identity hp (by decide) hr hs h⟩

/-- The denominators at `x = 21 * t + 8` are `p * r * s`, `2 * r`, and
`2 * s`, with the cofactors given below. -/
theorem decomposition_of_square_eight {p t : ℕ}
    (h : p + 4 = 5 * (21 * t + 8) ^ 2) : HasSierpinskiDecomposition p := by
  have hp : p = 2205 * t ^ 2 + 1680 * t + 316 := by
    apply Nat.add_right_cancel (m := 4)
    rw [h]
    ring
  rw [hp]
  exact decomposition_of_square_cofactor_identity
    (r := 315 * t ^ 2 + 249 * t + 49) (s := 735 * t ^ 2 + 511 * t + 89)
    (by positivity) (by positivity) (by positivity) (by ring)

/-- The denominators at `x = 21 * t + 13` are `p * r * s`, `2 * r`, and
`2 * s`, with the cofactors given below. -/
theorem decomposition_of_square_thirteen {p t : ℕ}
    (h : p + 4 = 5 * (21 * t + 13) ^ 2) : HasSierpinskiDecomposition p := by
  have hp : p = 2205 * t ^ 2 + 2730 * t + 841 := by
    apply Nat.add_right_cancel (m := 4)
    rw [h]
    ring
  rw [hp]
  exact decomposition_of_square_cofactor_identity
    (r := 315 * t ^ 2 + 381 * t + 115) (s := 735 * t ^ 2 + 959 * t + 313)
    (by positivity) (by positivity) (by positivity) (by ring)

/-- A square cofactor with root congruent to 8 or 13 modulo 21 gives a
decomposition. -/
theorem decomposition_of_square_cofactor {p x : ℕ} (h : p + 4 = 5 * x ^ 2)
    (hx : x % 21 = 8 ∨ x % 21 = 13) : HasSierpinskiDecomposition p := by
  rcases hx with hx | hx
  · have hx' : x = 21 * (x / 21) + 8 := by omega
    rw [hx'] at h
    exact decomposition_of_square_eight h
  · have hx' : x = 21 * (x / 21) + 13 := by omega
    rw [hx'] at h
    exact decomposition_of_square_thirteen h

/-- A counterexample in the residual progression with a square cofactor
must have root congruent to 1 or 20 modulo 21. -/
theorem square_root_residue_of_no_decomposition {p x : ℕ} (hp : p % 278460 = 1)
    (h : p + 4 = 5 * x ^ 2) (hn : ¬ HasSierpinskiDecomposition p) :
    x % 21 = 1 ∨ x % 21 = 20 := by
  have hp21 : p % 21 = 1 := by omega
  have hfive : (5 * (x ^ 2 % 21)) % 21 = 5 := by
    calc
      _ = (5 * x ^ 2) % 21 := (Nat.mul_mod 5 (x ^ 2) 21).symm
      _ = (p + 4) % 21 := by rw [h]
      _ = 5 := by rw [Nat.add_mod p 4 21, hp21]
  have hsquare : x ^ 2 % 21 = 1 := by omega
  have hroots : ∀ a : Fin 21, (a.val * a.val) % 21 = 1 →
      a.val = 1 ∨ a.val = 8 ∨ a.val = 13 ∨ a.val = 20 := by decide
  have hres : (x % 21 * (x % 21)) % 21 = 1 := by
    rw [← Nat.mul_mod, ← pow_two, hsquare]
  rcases hroots ⟨x % 21, Nat.mod_lt _ (by decide)⟩ hres with h1 | h8 | h13 | h20
  · exact Or.inl h1
  · exact (hn (decomposition_of_square_cofactor h (Or.inl h8))).elim
  · exact (hn (decomposition_of_square_cofactor h (Or.inr h13))).elim
  · exact Or.inr h20

/-- An admissible Pell-factor transfer gives a decomposition with denominators
`p * r * s`, `H * r`, `H * s` for the two exact quotients `r` and `s`. -/
theorem decomposition_of_square_pell_transfer {p q d v a b U V : ℕ}
    (hq : p + 4 = 5 * q ^ 2) (hd : v ^ 2 + 4 = 5 * d ^ 2) (hv : 0 < v)
    (ha : 0 < a) (hb : 0 < b)
    (hU : b * U = a * factorPlus q d v) (hV : a * V = b * factorMinus q d v)
    (hdivU : 5 * pellHead d v ∣ p + U) (hdivV : 5 * pellHead d v ∣ p + V) :
    HasSierpinskiDecomposition p := by
  let H := pellHead d v
  let r := (p + U) / (5 * H)
  let s := (p + V) / (5 * H)
  apply (SierpinskiPrimeNormalForm.hasSierpinskiDecomposition_iff_decomposition
    (by omega : 0 < p)).mpr
  exact ⟨p * r * s, H * r, H * s, denominators_of_square_pell_transfer
    hq hd hv ha hb hU hV hdivU hdivV⟩

/-- The two positive cofactor polynomials give unit fractions on the Pell progression. -/
theorem decomposition_of_pell_progression {p t : ℕ}
    (h : p + 4 = 5 * (107207100 * t + 6404581) ^ 2) : HasSierpinskiDecomposition p := by
  apply (SierpinskiPrimeNormalForm.hasSierpinskiDecomposition_iff_decomposition
    (by omega : 0 < p)).mpr
  exact ⟨_, _, _, denominators_of_pell_progression h⟩

/-- A residual square root obeys the earlier mod-21 condition and avoids
the new Pell progression. -/
theorem square_root_residues_of_no_decomposition {p q : ℕ} (hp : p % 278460 = 1)
    (hq : p + 4 = 5 * q ^ 2) (hn : ¬ HasSierpinskiDecomposition p) :
    (q % 21 = 1 ∨ q % 21 = 20) ∧ q % 107207100 ≠ 6404581 := by
  refine ⟨square_root_residue_of_no_decomposition hp hq hn, ?_⟩
  intro hres
  have hq' : q = 107207100 * (q / 107207100) + 6404581 := by omega
  rw [hq'] at hq
  exact hn (decomposition_of_pell_progression hq)

#print axioms decomposition_of_square_eight
#print axioms decomposition_of_square_thirteen
#print axioms decomposition_of_square_cofactor
#print axioms square_root_residue_of_no_decomposition
#print axioms decomposition_of_square_pell_transfer
#print axioms decomposition_of_pell_progression
#print axioms square_root_residues_of_no_decomposition

end SierpinskiSquareCofactor
