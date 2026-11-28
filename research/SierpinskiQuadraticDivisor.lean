import Init.Data.Nat.Coprime
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Ring.Basic

namespace SierpinskiQuadraticDivisor

/-- The quadratic divisor constructs a Type I solution at the prescribed `r`. -/
theorem typeI_of_quadraticDivisor_at {p h w f r : ℕ}
    (hh : 0 < h) (hf : 0 < f)
    (hrEq : 5 * w * h * r = p + f) (hquad : f ∣ p ^ 2 + 5 * w * h ^ 2)
    (hcop : f.Coprime (5 * w * h)) :
    ∃ s k : ℕ, 0 < s ∧ 0 < k ∧ f * s = p * r + h ∧
      r + s = k * h ∧ 5 * r * s * w = p * k + 1 := by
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
  refine ⟨s, k, hs, hk, hsEq, Nat.eq_of_mul_eq_mul_left hf ?_, ?_⟩
  · rw [hsum, ← hkEq]
    ring1
  · apply Nat.eq_of_mul_eq_mul_left hf
    calc
      f * (5 * r * s * w) = 5 * w * r * (f * s) := by ring1
      _ = p * (5 * w * r ^ 2) + 5 * w * h * r := by rw [hsEq]; ring1
      _ = p * (f * k) + f := by rw [hrEq, hkEq]; ring1
      _ = f * (p * k + 1) := by ring1

/-- The Type I equations of `SierpinskiPrimeNormalForm`, with the multiplier
`w` fixed by the divisor hypothesis. -/
theorem typeI_of_quadraticDivisor {p h w f : ℕ}
    (hp : 0 < p) (hh : 0 < h) (hw : 0 < w) (hf : 0 < f)
    (hpf : 5 * w * h ∣ p + f) (hquad : f ∣ p ^ 2 + 5 * w * h ^ 2)
    (hcop : f.Coprime (5 * w * h)) :
    ∃ r s k : ℕ, 0 < r ∧ 0 < s ∧ 0 < k ∧
      r + s = k * h ∧ 5 * r * s * w = p * k + 1 := by
  let r := (p + f) / (5 * w * h)
  have hrEq : 5 * w * h * r = p + f := Nat.mul_div_cancel' hpf
  have hr : 0 < r := Nat.div_pos (Nat.le_of_dvd (Nat.add_pos_left hp f) hpf)
    (Nat.mul_pos (Nat.mul_pos (by decide) hw) hh)
  obtain ⟨s, k, hs, hk, _, hsum, hprod⟩ :=
    typeI_of_quadraticDivisor_at hh hf hrEq hquad hcop
  exact ⟨r, s, k, hr, hs, hk, hsum, hprod⟩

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

#print axioms typeI_of_quadraticDivisor_at
#print axioms typeI_of_quadraticDivisor
#print axioms typeI_of_quotientDivisor
#print axioms typeI_of_mod278460

private theorem typeII_factor_balance {m r s f g : ℕ}
    (hr : f + 1 = m * r) (hs : g + 1 = m * s) :
    f * g + m * (r + s) = 1 + (m * r) * (m * s) := by
  calc
    _ = f * g + (m * r + m * s) := by ring1
    _ = _ := by rw [← hr, ← hs]; ring1

/-- A positive divisor in the residue class `-1` gives a Type II witness
with the specified multipliers. -/
theorem typeII_of_dualDivisor {p w h f : ℕ}
    (hh : 0 < h) (hw : 0 < w) (_hf : 0 < f)
    (hd : f ∣ 1 + 5 * w * h ^ 2 * p) (hfmod : 5 * w * h ∣ f + 1) :
    ∃ r s k : ℕ, 0 < r ∧ 0 < s ∧ 0 < k ∧
      r + s = k * h ∧ 5 * r * s * w = p + k := by
  let m := 5 * w * h
  have hm : 0 < m := Nat.mul_pos (Nat.mul_pos (by decide) hw) hh
  obtain ⟨g, hg⟩ := hd
  have hprod : f * g = 1 + m * (h * p) := by
    rw [← hg]
    dsimp [m]
    ring1
  have hgpos : 0 < g := by
    by_contra hn
    simp [Nat.eq_zero_of_not_pos hn] at hprod
    omega
  obtain ⟨r, hr⟩ := hfmod
  change f + 1 = m * r at hr
  have hgmod : m ∣ g + 1 := by
    apply (Nat.dvd_add_iff_left (Nat.dvd_mul_right m (h * p))).2
    refine ⟨r * g, ?_⟩
    calc
      _ = f * g + g := by rw [hprod]; ring1
      _ = (f + 1) * g := by ring1
      _ = _ := by rw [hr]; ring1
  obtain ⟨s, hs⟩ := hgmod
  have hrpos : 0 < r := by
    by_contra hn
    simp [Nat.eq_zero_of_not_pos hn] at hr
  have hspos : 0 < s := by
    by_contra hn
    simp [Nat.eq_zero_of_not_pos hn] at hs
  have hbalance := typeII_factor_balance hr hs
  rw [hprod] at hbalance
  have hscaled : m * (h * p + (r + s)) = m * (h * (5 * r * s * w)) := by
    rw [Nat.mul_add, show m * (h * (5 * r * s * w)) = (m * r) * (m * s) by
      dsimp [m]; ring1]
    omega
  have hsum := Nat.mul_left_cancel hm hscaled
  -- The positive sum forces the difference to be a positive cofactor.
  have hle : p ≤ 5 * r * s * w := by
    apply Nat.le_of_mul_le_mul_left (c := h)
    · rw [← hsum]
      omega
    · exact hh
  let k := 5 * r * s * w - p
  have hkEq : 5 * r * s * w = p + k := by dsimp [k]; omega
  have hrs : r + s = k * h := by
    rw [hkEq, Nat.mul_add, Nat.mul_comm h k] at hsum
    omega
  have hk : 0 < k := by
    by_contra hn
    simp [Nat.eq_zero_of_not_pos hn] at hrs
    omega
  exact ⟨r, s, k, hrpos, hspos, hk, hrs, hkEq⟩

/-- The exact dual divisor criterion for the Type II equations. -/
theorem typeII_iff_dualDivisor {p w h : ℕ}
    (_hp : 0 < p) (hw : 0 < w) (hh : 0 < h) :
    (∃ r s k : ℕ, 0 < r ∧ 0 < s ∧ 0 < k ∧
      r + s = k * h ∧ 5 * r * s * w = p + k) ↔
    ∃ f : ℕ, 0 < f ∧ f ∣ 1 + 5 * w * h ^ 2 * p ∧ 5 * w * h ∣ f + 1 := by
  constructor
  · rintro ⟨r, s, k, hrpos, hspos, _, hsum, hsol⟩
    let m := 5 * w * h
    let f := m * r - 1
    let g := m * s - 1
    have hm : 5 ≤ m := by
      calc
        5 ≤ 5 * w := by simpa using Nat.mul_le_mul_left 5 hw
        _ ≤ m := by simpa [m] using Nat.mul_le_mul_left (5 * w) hh
    have hrge : 5 ≤ m * r := hm.trans (by simpa using Nat.mul_le_mul_left m hrpos)
    have hsge : 5 ≤ m * s := hm.trans (by simpa using Nat.mul_le_mul_left m hspos)
    have hr : f + 1 = m * r := by dsimp [f]; omega
    have hs : g + 1 = m * s := by dsimp [g]; omega
    have hbalance := typeII_factor_balance hr hs
    have hmul : (m * r) * (m * s) = 5 * w * h ^ 2 * p + m * (r + s) := by
      calc
        _ = 5 * w * h ^ 2 * (5 * r * s * w) := by dsimp [m]; ring1
        _ = _ := by rw [hsol, hsum]; dsimp [m]; ring1
    rw [hmul] at hbalance
    exact ⟨f, by omega, ⟨g, by omega⟩, ⟨r, hr⟩⟩
  · rintro ⟨f, hf, hd, hfmod⟩
    exact typeII_of_dualDivisor hh hw hf hd hfmod

/-- At `w = 1` and `h = 2`, a divisor of the quotient with residue 2, 3
or 4 modulo 5 gives a Type II witness by multiplying by 7, 3 or 1. -/
theorem typeII_of_mod278460 {p d : ℕ}
    (hpmod : p % 278460 = 1)
    (hd : d ∣ (20 * p + 1) / 21) (hdmod : d % 5 ≠ 1) :
    ∃ r s k : ℕ, 0 < r ∧ 0 < s ∧ 0 < k ∧
      r + s = k * 2 ∧ 5 * r * s = p + k := by
  have h21 : 21 ∣ 20 * p + 1 := by omega
  have hquot := Nat.mul_div_cancel' h21
  have hdfull : d ∣ 20 * p + 1 := by
    rw [← hquot]
    exact Nat.dvd_mul_left_of_dvd hd 21
  have hd0 : d % 5 ≠ 0 := by
    intro hz
    have h := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero hz) hdfull)
    omega
  have useFactor (a : ℕ) (ha : a ∣ 21) (hamod : (a * d) % 5 = 4) :
      ∃ r s k : ℕ, 0 < r ∧ 0 < s ∧ 0 < k ∧
        r + s = k * 2 ∧ 5 * r * s = p + k := by
    have hfull : a * d ∣ 20 * p + 1 := by
      rw [← hquot]
      exact Nat.mul_dvd_mul ha hd
    have hodd : (a * d) % 2 ≠ 0 := by
      intro hz
      have h := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero hz) hfull)
      omega
    have hfmod : 10 ∣ a * d + 1 := by omega
    have hf : 0 < a * d := Nat.pos_of_dvd_of_pos hfull (by omega)
    have hd' : a * d ∣ 1 + 5 * 1 * 2 ^ 2 * p := by
      convert hfull using 1
      ring1
    simpa using typeII_of_dualDivisor (h := 2) (w := 1) (by decide) (by decide)
      hf hd' (by simpa using hfmod)
  have hres : d % 5 = 2 ∨ d % 5 = 3 ∨ d % 5 = 4 := by omega
  rcases hres with h2 | h3 | h4
  · exact useFactor 7 (by decide) (by rw [Nat.mul_mod, h2])
  · exact useFactor 3 (by decide) (by rw [Nat.mul_mod, h3])
  · exact useFactor 1 (by decide) (by simpa using h4)

#print axioms typeII_of_dualDivisor
#print axioms typeII_iff_dualDivisor
#print axioms typeII_of_mod278460

end SierpinskiQuadraticDivisor
