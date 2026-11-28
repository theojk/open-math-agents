import Init.Data.Nat.Gcd
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Ring.Basic

/-!
For fixed positive weight `m` and offset `k`, write `H = 5 * m * k` and
`C = H * k + 1`. The witness equations are those of
`SierpinskiPrimeNormalForm`, with its multiplier `w` and offset `h`
written here as `m` and `k`. We reprove the factor identities directly,
including the Type II identity used in `SierpinskiQuadraticDivisor`.
-/

namespace SierpinskiFixedWeightObstruction

local notation "H(" m ", " k ")" => (5 * m * k)
local notation "C(" m ", " k ")" => (5 * m * k ^ 2 + 1)

private theorem five_le_modulus {m k : ℕ} (hm : 0 < m) (hk : 0 < k) :
    5 ≤ H(m, k) :=
  (by simpa using Nat.mul_le_mul_left 5 hm : 5 ≤ 5 * m).trans
    (by simpa using Nat.mul_le_mul_left (5 * m) hk)

private theorem base_eq (m k : ℕ) : C(m, k) = H(m, k) * k + 1 := by
  ring1

private theorem dvd_succ_iff_residue {H d : ℕ} (hH : 1 < H) :
    H ∣ d + 1 ↔ d % H = H - 1 := by
  have hone : 1 % H = 1 := Nat.mod_eq_of_lt hH
  have hmod := Nat.mod_lt d (show 0 < H by omega)
  constructor
  · intro hd
    have hz := Nat.mod_eq_zero_of_dvd hd
    rw [Nat.add_mod, hone] at hz
    by_contra hne
    rw [Nat.mod_eq_of_lt (show d % H + 1 < H by omega)] at hz
    omega
  · intro hd
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod, hone, hd, show H - 1 + 1 = H by omega, Nat.mod_self]

/-- The square of the least representative of residue `-1` exceeds `C`. -/
theorem base_lt_residue_sq {m k : ℕ} (hm : 0 < m) (hk : 0 < k) :
    C(m, k) < (H(m, k) - 1) ^ 2 := by
  rw [base_eq]
  have hmul : 5 * k ≤ H(m, k) :=
    Nat.mul_le_mul_right k (by simpa using Nat.mul_le_mul_left 5 hm)
  generalize H(m, k) = H at hmul ⊢
  have hlt : H * (k + 2) < H * H :=
    Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  have hsq : (H - 1) ^ 2 + H * 2 = H * H + 1 := by
    obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show H ≠ 0 by omega)
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
    ring1
  rw [Nat.mul_add] at hlt
  omega

/-- A divisor of `C` in residue `-1` would force its complementary divisor
into the same residue, exceeding the bound on their product. -/
theorem no_base_divisor {m k d : ℕ} (hm : 0 < m) (hk : 0 < k)
    (hd : d ∣ C(m, k)) : d % H(m, k) ≠ H(m, k) - 1 := by
  intro hdmod
  obtain ⟨e, he⟩ := hd
  let H := H(m, k)
  have hH : 1 < H := lt_of_lt_of_le (by decide) (five_le_modulus hm hk)
  have hprod : d * e = H * k + 1 := he.symm.trans (base_eq m k)
  have hddvd : H ∣ d + 1 := (dvd_succ_iff_residue hH).2 hdmod
  have hedvd : H ∣ e + 1 := by
    apply (Nat.dvd_add_iff_left (Nat.dvd_mul_right H k)).2
    rw [show e + 1 + H * k = (d + 1) * e by
      rw [Nat.add_mul, one_mul, hprod]
      ring1]
    exact Nat.dvd_mul_right_of_dvd hddvd e
  have hemod := (dvd_succ_iff_residue hH).1 hedvd
  have hdle : H - 1 ≤ d := hdmod ▸ Nat.mod_le d H
  have hele : H - 1 ≤ e := hemod ▸ Nat.mod_le e H
  have hle : (H - 1) ^ 2 ≤ C(m, k) := by
    rw [pow_two, he]
    exact Nat.mul_le_mul hdle hele
  exact (not_le_of_gt (base_lt_residue_sq hm hk)) hle

/-- Multiplication by a cofactor whose divisors all have residue `1`
preserves the obstruction. -/
theorem no_product_divisor {m k Q d : ℕ} (hm : 0 < m) (hk : 0 < k)
    (hQ : ∀ b : ℕ, b ∣ Q → b % H(m, k) = 1)
    (hd : d ∣ C(m, k) * Q) : d % H(m, k) ≠ H(m, k) - 1 := by
  obtain ⟨a, b, ha, hb, rfl⟩ := Nat.dvd_mul.mp hd
  intro hdmod
  rw [Nat.mul_mod, hQ b hb, Nat.mul_one, Nat.mod_mod] at hdmod
  exact no_base_divisor hm hk ha hdmod

/-- The positive factors from the balance equation are `H * r - a` and
`H * s - a`. Their product is `a ^ 2 + H * b`. -/
private theorem no_witness_of_balance {m k Q r s a b : ℕ}
    (hm : 0 < m) (hk : 0 < k) (hb : 0 < b)
    (ha : a % H(m, k) = 1)
    (hQ : ∀ d : ℕ, d ∣ Q → d % H(m, k) = 1)
    (hfactor : a ^ 2 + H(m, k) * b = C(m, k) * Q)
    (hbalance : H(m, k) * r * s = a * (r + s) + b) : False := by
  let H := H(m, k)
  have hH : 1 < H := lt_of_lt_of_le (by decide) (five_le_modulus hm hk)
  change (H * r) * s = a * (r + s) + b at hbalance
  have hr : a < H * r := by
    apply Nat.lt_of_mul_lt_mul_right (a := s)
    rw [hbalance, Nat.mul_add]
    omega
  have hs : a < H * s := by
    apply Nat.lt_of_mul_lt_mul_right (a := r)
    rw [show H * s * r = H * r * s by ring1, hbalance, Nat.mul_add]
    omega
  let f := H * r - a
  let g := H * s - a
  have hf : f + a = H * r := Nat.sub_add_cancel (Nat.le_of_lt hr)
  have hg : g + a = H * s := Nat.sub_add_cancel (Nat.le_of_lt hs)
  have hprod : f * g = a ^ 2 + H * b := by
    have hscaled : (H * r) * (H * s) = a * (H * (r + s)) + H * b := by
      calc
        _ = H * (H * r * s) := by ring1
        _ = _ := by rw [hbalance]; ring1
    rw [← hf, ← hg] at hscaled
    have hsum : H * (r + s) = f + g + 2 * a := by
      rw [Nat.mul_add, ← hf, ← hg]
      ring1
    rw [hsum,
      show (f + a) * (g + a) = f * g + a * (f + g) + a ^ 2 by ring1,
      show a * (f + g + 2 * a) = a * (f + g) + 2 * a ^ 2 by ring1] at hscaled
    omega
  have hz : (f + a) % H = 0 := by rw [hf, Nat.mul_mod_right]
  rw [Nat.add_mod, ha] at hz
  have hfmod : f % H = H - 1 := by
    apply (dvd_succ_iff_residue hH).1
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod, Nat.mod_eq_of_lt hH]
    exact hz
  exact no_product_divisor hm hk hQ (show f ∣ C(m, k) * Q from
    ⟨g, (hprod.trans hfactor).symm⟩) hfmod

/-- The linear cofactor condition rules out a Type II witness at weight
`m` and offset `k`. -/
theorem no_typeII {m k n Q : ℕ} (hm : 0 < m) (hk : 0 < k)
    (hn : n % H(m, k) = 1)
    (hQ : ∀ d : ℕ, d ∣ Q → d % H(m, k) = 1)
    (hfactor : 5 * m * k ^ 2 * n + 1 = C(m, k) * Q) :
    ¬ ∃ r s t : ℕ, 0 < r ∧ 0 < s ∧ 0 < t ∧
      r + s = t * k ∧ 5 * m * r * s = n + t := by
  rintro ⟨r, s, t, _, _, _, hsum, hsol⟩
  have hnpos : 0 < n := by
    have := Nat.mod_le n (H(m, k))
    omega
  refine no_witness_of_balance (r := r) (s := s) hm hk (Nat.mul_pos hk hnpos)
    (Nat.mod_eq_of_lt (lt_of_lt_of_le (by decide) (five_le_modulus hm hk)))
    hQ ?_ ?_
  · rw [← hfactor]
    ring1
  · calc
      H(m, k) * r * s = k * (5 * m * r * s) := by ring1
      _ = 1 * (r + s) + k * n := by rw [hsol, hsum]; ring1

/-- The quadratic cofactor condition rules out a Type I witness at weight
`m` and offset `k`. -/
theorem no_typeI {m k n Q : ℕ} (hm : 0 < m) (hk : 0 < k)
    (hn : n % H(m, k) = 1)
    (hQ : ∀ d : ℕ, d ∣ Q → d % H(m, k) = 1)
    (hfactor : n ^ 2 + 5 * m * k ^ 2 = C(m, k) * Q) :
    ¬ ∃ r s t : ℕ, 0 < r ∧ 0 < s ∧ 0 < t ∧
      r + s = t * k ∧ 5 * m * r * s = n * t + 1 := by
  rintro ⟨r, s, t, _, _, _, hsum, hsol⟩
  refine no_witness_of_balance (r := r) (s := s) hm hk hk hn hQ ?_ ?_
  · rw [← hfactor]
    ring1
  · calc
      H(m, k) * r * s = k * (5 * m * r * s) := by ring1
      _ = n * (r + s) + k := by rw [hsol, hsum]; ring1

#print axioms no_base_divisor
#print axioms no_product_divisor
#print axioms no_typeII
#print axioms no_typeI

end SierpinskiFixedWeightObstruction
