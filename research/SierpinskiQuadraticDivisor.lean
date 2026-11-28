import Init.Data.Nat.Coprime
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Ring.Basic

namespace SierpinskiQuadraticDivisor

/-- The Type I equations of `SierpinskiPrimeNormalForm`, with the multiplier
`w` fixed by the divisor hypothesis. The proof uses no preceding project lemmas. -/
theorem typeI_of_quadraticDivisor {p h w f : ℕ}
    (hp : 0 < p) (hh : 0 < h) (hw : 0 < w) (hf : 0 < f)
    (hpf : 5 * w * h ∣ p + f) (hquad : f ∣ p ^ 2 + 5 * w * h ^ 2)
    (hcop : f.Coprime (5 * w * h)) :
    ∃ r s k : ℕ, 0 < r ∧ 0 < s ∧ 0 < k ∧
      r + s = k * h ∧ 5 * r * s * w = p * k + 1 := by
  let r := (p + f) / (5 * w * h)
  have hrEq : 5 * w * h * r = p + f := Nat.mul_div_cancel' hpf
  have hr : 0 < r := by
    by_contra hn
    have hz : r = 0 := Nat.eq_zero_of_not_pos hn
    simp [hz] at hrEq
    omega
  have hpr : f ∣ p * r + h := by
    apply hcop.dvd_of_dvd_mul_left
    rw [show 5 * w * h * (p * r + h) = (p ^ 2 + 5 * w * h ^ 2) + p * f by
      calc
        _ = p * (5 * w * h * r) + 5 * w * h ^ 2 := by ring1
        _ = _ := by rw [hrEq]; ring1]
    exact Nat.dvd_add hquad (Nat.dvd_mul_left f p)
  let s := (p * r + h) / f
  have hsEq : f * s = p * r + h := Nat.mul_div_cancel' hpr
  have hs : 0 < s := by
    by_contra hn
    have hz : s = 0 := Nat.eq_zero_of_not_pos hn
    simp [hz] at hsEq
    omega
  have hsum : f * (r + s) = h * (5 * w * r ^ 2 + 1) := by
    calc
      _ = f * r + f * s := by ring1
      _ = (p + f) * r + h := by rw [hsEq]; ring1
      _ = _ := by rw [← hrEq]; ring1
  have hdiv : f ∣ 5 * w * r ^ 2 + 1 := by
    have hc : f.Coprime h := Nat.Coprime.coprime_dvd_right (Nat.dvd_mul_left h (5 * w)) hcop
    exact hc.dvd_of_dvd_mul_left ⟨r + s, hsum.symm⟩
  let k := (5 * w * r ^ 2 + 1) / f
  have hkEq : f * k = 5 * w * r ^ 2 + 1 := Nat.mul_div_cancel' hdiv
  have hk : 0 < k := by
    by_contra hn
    have hz : k = 0 := Nat.eq_zero_of_not_pos hn
    simp [hz] at hkEq
  refine ⟨r, s, k, hr, hs, hk, Nat.eq_of_mul_eq_mul_left hf ?_, ?_⟩
  · rw [hsum, ← hkEq]
    ring1
  · apply Nat.eq_of_mul_eq_mul_left hf
    calc
      f * (5 * r * s * w) = 5 * w * r * (f * s) := by ring1
      _ = p * (5 * w * r ^ 2) + 5 * w * h * r := by rw [hsEq]; ring1
      _ = p * (f * k) + f := by rw [hrEq, hkEq]; ring1
      _ = f * (p * k + 1) := by ring1

/-- A divisor of the quotient with residue 2, 3 or 4 modulo 5 supplies a
divisor with residue 4 of the full quadratic, by using a factor of 6. -/
theorem typeI_of_quotientDivisor {p d : ℕ}
    (hp : 0 < p) (hpmod : p % 5 = 1) (hsix : 6 ∣ p ^ 2 + 5)
    (hd : d ∣ (p ^ 2 + 5) / 6) (hdmod : d % 5 ≠ 1) :
    ∃ r s k : ℕ, 0 < r ∧ 0 < s ∧ 0 < k ∧
      r + s = k ∧ 5 * r * s = p * k + 1 := by
  have hquad : 6 * ((p ^ 2 + 5) / 6) = p ^ 2 + 5 := Nat.mul_div_cancel' hsix
  have hdquad : d ∣ p ^ 2 + 5 := by
    rw [← hquad]
    exact Nat.dvd_mul_left_of_dvd hd 6
  have hpquad : (p ^ 2 + 5) % 5 = 1 := by
    rw [Nat.add_mod, pow_two, Nat.mul_mod, hpmod]
  have hd0 : d % 5 ≠ 0 := by
    intro hz
    have hfive := Nat.dvd_trans (Nat.dvd_of_mod_eq_zero hz) hdquad
    exact Nat.noConfusion (hpquad.symm.trans (Nat.mod_eq_zero_of_dvd hfive))
  have useFactor (a : ℕ) (ha : a ∣ 6) (hamod : (a * d) % 5 = 4) :
      ∃ r s k : ℕ, 0 < r ∧ 0 < s ∧ 0 < k ∧
        r + s = k ∧ 5 * r * s = p * k + 1 := by
    have hf : 0 < a * d := by
      by_contra hn
      rw [Nat.eq_zero_of_not_pos hn] at hamod
      contradiction
    have hfquad : a * d ∣ p ^ 2 + 5 := by
      rw [← hquad]
      exact Nat.mul_dvd_mul ha hd
    have hsum : 5 ∣ p + a * d := by
      apply Nat.dvd_of_mod_eq_zero
      rw [Nat.add_mod, hpmod, hamod]
    have hcop : (a * d).Coprime 5 := by
      change Nat.gcd (a * d) 5 = 1
      rw [Nat.gcd_comm, Nat.gcd_rec, hamod]
      decide
    simpa using typeI_of_quadraticDivisor (h := 1) (w := 1) hp
      (by decide) (by decide) hf (by simpa using hsum)
      (by simpa using hfquad) (by simpa using hcop)
  have hres : d % 5 = 2 ∨ d % 5 = 3 ∨ d % 5 = 4 := by omega
  rcases hres with h2 | h3 | h4
  · exact useFactor 2 (by decide) (by rw [Nat.mul_mod, h2])
  · exact useFactor 3 (by decide) (by rw [Nat.mul_mod, h3])
  · exact useFactor 1 (by decide) (by simpa using h4)

/-- Symbolic quotient test on the class left by `SierpinskiResidueCover`.
In particular it applies when `d` is a prime divisor of the displayed polynomial. -/
theorem typeI_of_mod278460 {p d : ℕ}
    (hpmod : p % 278460 = 1)
    (hd : d ∣ 12923328600 * (p / 278460) ^ 2 + 92820 * (p / 278460) + 1)
    (hdmod : d % 5 ≠ 1) :
    ∃ r s k : ℕ, 0 < r ∧ 0 < s ∧ 0 < k ∧
      r + s = k ∧ 5 * r * s = p * k + 1 := by
  let n := p / 278460
  have hpEq : p = 278460 * n + 1 := by
    dsimp [n]
    omega
  let q := 12923328600 * n ^ 2 + 92820 * n + 1
  have hq : p ^ 2 + 5 = 6 * q := by
    rw [hpEq]
    dsimp [q]
    ring1
  have hquot : (p ^ 2 + 5) / 6 = q := by
    apply Nat.div_eq_of_eq_mul_left (by decide)
    rw [hq, Nat.mul_comm 6 q]
  exact typeI_of_quotientDivisor (by omega) (by omega) ⟨q, hq⟩
    (by rw [hquot]; exact hd) hdmod

#print axioms typeI_of_quadraticDivisor
#print axioms typeI_of_quotientDivisor
#print axioms typeI_of_mod278460

end SierpinskiQuadraticDivisor
