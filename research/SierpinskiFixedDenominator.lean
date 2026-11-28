import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Ring.Basic
import Lean.Elab.Tactic.Omega

/-! Exact two-term splitting for a prescribed first denominator in 5/p. -/

namespace SierpinskiFixedDenominator

/-- The equation k/B = 1/y + 1/z with positive denominators. -/
def TwoTerms (k B : ℕ) : Prop :=
  ∃ y z : ℕ, 0 < y ∧ 0 < z ∧ k * y * z = B * (y + z)

/-- A divisor congruent to minus the prescribed shift modulo k. -/
def HasDivisor (k n shift : ℕ) : Prop := ∃ d : ℕ, d ∣ n ∧ k ∣ shift + d

private theorem product_balance {k B y z d e : ℕ}
    (hy : k * y = B + d) (hz : k * z = B + e) :
    k * (k * y * z) + B ^ 2 = k * (B * (y + z)) + d * e := by
  calc
    _ = (k * y) * (k * z) + B ^ 2 := by ring1
    _ = B * (k * y + k * z) + d * e := by rw [hy, hz]; ring1
    _ = _ := by ring1

private theorem complement {k B d e : ℕ} (hcop : k.Coprime B)
    (he : d * e = B ^ 2) (hd : k ∣ B + d) : k ∣ B + e := by
  apply hcop.dvd_of_dvd_mul_left
  have eqn : B * (B + e) = (B + d) * e := by
    rw [Nat.add_mul, he]; ring1
  rw [eqn]
  exact Nat.dvd_mul_right_of_dvd hd e

/-- Clearing the fractions gives two complementary positive divisors of B². -/
theorem twoTerms_iff_divisor {k B : ℕ} (hk : 0 < k) (hB : 0 < B) (hcop : k.Coprime B) :
    TwoTerms k B ↔ HasDivisor k (B ^ 2) B := by
  constructor
  · rintro ⟨y, z, hy, hz, eqn⟩
    have lt_y : B < k * y := by
      apply Nat.lt_of_mul_lt_mul_right (a := z)
      rw [eqn, Nat.mul_add]
      have := Nat.mul_pos hB hy
      omega
    have lt_z : B < k * z := by
      apply Nat.lt_of_mul_lt_mul_right (a := y)
      rw [Nat.mul_right_comm k z y, eqn, Nat.mul_add]
      have := Nat.mul_pos hB hz
      omega
    let d := k * y - B
    let e := k * z - B
    have hdy : k * y = B + d := by dsimp [d]; omega
    have hez : k * z = B + e := by dsimp [e]; omega
    have bal := product_balance hdy hez
    rw [eqn] at bal
    exact ⟨d, ⟨e, by omega⟩, ⟨y, hdy.symm⟩⟩
  · rintro ⟨d, ⟨e, he⟩, ⟨y, hy⟩⟩
    obtain ⟨z, hz⟩ := complement hcop he.symm ⟨y, hy⟩
    have hpos {a b : ℕ} (hh : B + a = k * b) : 0 < b := by
      by_contra! hzero
      simp [show b = 0 by omega] at hh
      omega
    have bal := product_balance hy.symm hz.symm
    rw [← he] at bal
    exact ⟨y, z, hpos hy, hpos hz, Nat.eq_of_mul_eq_mul_left hk (by omega)⟩

/-- Splitting k/(pM) has two divisor tests on M². The second accounts for
solutions in which only one of the remaining denominators is divisible by p. -/
theorem twoTerms_prime_mul_iff {p k M : ℕ} (hp : p.Prime) (hk : 0 < k)
    (hM : 0 < M) (hcp : k.Coprime p) (hcM : k.Coprime M) :
    TwoTerms k (p * M) ↔ HasDivisor k (M ^ 2) M ∨ HasDivisor k (M ^ 2) (p * M) := by
  have hcop := hcp.mul_right hcM
  rw [twoTerms_iff_divisor hk (Nat.mul_pos hp.pos hM) hcop]
  have lift {d : ℕ} (hd : d ∣ M ^ 2) : d ∣ (p * M) ^ 2 := by
    rw [Nat.mul_pow]
    exact Nat.dvd_mul_left_of_dvd hd _
  have strip {d : ℕ} (hpd : ¬ p ∣ d) (hd : d ∣ (p * M) ^ 2) : d ∣ M ^ 2 := by
    rw [Nat.mul_pow] at hd
    exact ((hp.coprime_iff_not_dvd.mpr hpd).symm.pow_right 2).dvd_of_dvd_mul_left hd
  constructor
  · rintro ⟨d, ⟨e, hde⟩, hsum⟩
    have hsum' := complement hcop hde.symm hsum
    by_cases hpd : p ∣ d
    · by_cases hpe : p ∣ e
      · obtain ⟨u, hu⟩ := hpd
        obtain ⟨v, hv⟩ := hpe
        have hdiv : M ^ 2 = u * v := by
          apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hp.pos hp.pos)
          calc
            (p * p) * M ^ 2 = (p * M) ^ 2 := by ring1
            _ = (p * p) * (u * v) := by rw [hde, hu, hv]; ring1
        refine Or.inl ⟨u, ⟨v, hdiv⟩, hcp.dvd_of_dvd_mul_left ?_⟩
        simpa only [hu, Nat.mul_add] using hsum
      · exact Or.inr ⟨e, strip hpe ⟨d, hde.trans (Nat.mul_comm d e)⟩, hsum'⟩
    · exact Or.inr ⟨d, strip hpd ⟨e, hde⟩, hsum⟩
  · rintro (⟨d, ⟨e, hde⟩, hsum⟩ | ⟨d, hd, hsum⟩)
    · refine ⟨p * d, ⟨p * e, by rw [Nat.mul_pow, hde]; ring1⟩, ?_⟩
      rw [← Nat.mul_add]
      exact Nat.dvd_mul_left_of_dvd hsum p
    · exact ⟨d, lift hd, hsum⟩

/-- A literal first denominator M=(p+k)/5 works if and only if either
divisor test succeeds. Primality of p is used to separate its two copies. -/
theorem fixed_denominator_iff {p k M : ℕ} (hp : p.Prime) (hk : 0 < k) (hM : 0 < M)
    (hcp : k.Coprime p) (hcM : k.Coprime M) (hpiv : 5 * M = p + k) :
    (∃ y z : ℕ, 0 < y ∧ 0 < z ∧ 5 * M * y * z = p * (M * y + M * z + y * z)) ↔
      HasDivisor k (M ^ 2) M ∨ HasDivisor k (M ^ 2) (p * M) := by
  rw [← twoTerms_prime_mul_iff hp hk hM hcp hcM]
  have eqn (y z : ℕ) :
      (5 * M * y * z = p * (M * y + M * z + y * z)) ↔
      (k * y * z = (p * M) * (y + z)) := by
    rw [hpiv, show (p + k) * y * z = k * y * z + p * y * z by ring1,
      show p * (M * y + M * z + y * z) = p * M * (y + z) + p * y * z by ring1]
    omega
  constructor
  · rintro ⟨y, z, hy, hz, he⟩; exact ⟨y, z, hy, hz, (eqn y z).mp he⟩
  · rintro ⟨y, z, hy, hz, he⟩; exact ⟨y, z, hy, hz, (eqn y z).mpr he⟩

/-- With 5M=p+k, taking the complementary divisor of M² removes p from the
second congruence altogether. -/
theorem second_target_iff {p k M : ℕ} (hcM : k.Coprime M) (hpiv : 5 * M = p + k) :
    HasDivisor k (M ^ 2) (p * M) ↔ ∃ e : ℕ, e ∣ M ^ 2 ∧ k ∣ 5 * e + 1 := by
  have replace_shift (d : ℕ) : k ∣ p * M + d ↔ k ∣ 5 * M ^ 2 + d := by
    have eq : 5 * M ^ 2 + d = (p * M + d) + k * M := by
      calc
        _ = (5 * M) * M + d := by ring1
        _ = _ := by rw [hpiv]; ring1
    rw [eq]
    exact Nat.dvd_add_iff_left (Nat.dvd_mul_right k M)
  constructor
  · rintro ⟨d, ⟨e, he⟩, hsum⟩
    have hcop := Nat.Coprime.coprime_dvd_right (show d ∣ M ^ 2 from ⟨e, he⟩) (hcM.pow_right 2)
    refine ⟨e, ⟨d, he.trans (Nat.mul_comm d e)⟩, hcop.dvd_of_dvd_mul_left ?_⟩
    rw [show d * (5 * e + 1) = 5 * M ^ 2 + d by rw [he]; ring1]
    exact (replace_shift d).mp hsum
  · rintro ⟨e, ⟨d, he⟩, hsum⟩
    refine ⟨d, ⟨e, he.trans (Nat.mul_comm e d)⟩, (replace_shift d).mpr ?_⟩
    rw [show 5 * M ^ 2 + d = d * (5 * e + 1) by rw [he]; ring1]
    exact Nat.dvd_mul_left_of_dvd hsum d

/-- The admissible offsets at a given denominator M divide M+d or 5d+1 for
some d dividing M². Only the offset k=5M-p depends on the input prime. -/
theorem fixed_denominator_iff_offsets {p k M : ℕ} (hp : p.Prime) (hk : 0 < k) (hM : 0 < M)
    (hcp : k.Coprime p) (hcM : k.Coprime M) (hpiv : 5 * M = p + k) :
    (∃ y z : ℕ, 0 < y ∧ 0 < z ∧ 5 * M * y * z = p * (M * y + M * z + y * z)) ↔
      ∃ d : ℕ, d ∣ M ^ 2 ∧ (k ∣ M + d ∨ k ∣ 5 * d + 1) := by
  rw [fixed_denominator_iff hp hk hM hcp hcM hpiv, second_target_iff hcM hpiv]
  constructor
  · rintro (⟨d, hd, hsum⟩ | ⟨d, hd, hsum⟩)
    · exact ⟨d, hd, Or.inl hsum⟩
    · exact ⟨d, hd, Or.inr hsum⟩
  · rintro ⟨d, hd, hsum | hsum⟩
    · exact Or.inl ⟨d, hd, hsum⟩
    · exact Or.inr ⟨d, hd, hsum⟩

#print axioms fixed_denominator_iff_offsets

#print axioms twoTerms_iff_divisor
#print axioms fixed_denominator_iff

end SierpinskiFixedDenominator
