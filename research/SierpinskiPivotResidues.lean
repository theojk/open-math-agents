import SierpinskiFixedDenominator
import Mathlib.Data.Nat.ModEq

/-! Uniform residue tests at a fixed first denominator using only the known factor L. -/

namespace SierpinskiPivotResidues

open SierpinskiFixedDenominator

/-- Test the divisors a Q^e of (LQ)^2, with a|L² and e=0,1,2, at a residue u of Q and p. -/
def residueTable (k L : ℕ) (exceptional : List ℕ) : Bool :=
  (List.finRange k).all fun u =>
    exceptional.contains u.val || (List.range (L ^ 2 + 1)).any fun a =>
      decide (a ∣ L ^ 2) && [0, 1, 2].any fun e =>
        let z := a * u.val ^ e
        (L * u.val + z) % k == 0 || (u.val * (L * u.val) + z) % k == 0

private theorem two_targets {k L p Q : ℕ} {exceptional : List ℕ}
    (hk : 0 < k) (ht : residueTable k L exceptional = true)
    (hout : p % k ∉ exceptional) (hQ : Q % k = p % k) :
    HasDivisor k ((L * Q) ^ 2) (L * Q) ∨ HasDivisor k ((L * Q) ^ 2) (p * (L * Q)) := by
  let u : Fin k := ⟨p % k, Nat.mod_lt _ hk⟩
  have hu := List.all_eq_true.mp ht u (List.mem_finRange u)
  have hu0 : exceptional.contains u.val = false := by simpa [u] using hout
  simp only [hu0, Bool.false_or] at hu
  obtain ⟨a, _, ha⟩ := List.any_eq_true.mp hu
  obtain ⟨had, ha⟩ := Bool.and_eq_true_iff.mp ha
  obtain ⟨e, he, heq⟩ := List.any_eq_true.mp ha
  have had' : a ∣ L ^ 2 := of_decide_eq_true had
  have hpow : Q ^ e ∣ Q ^ 2 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> simp [pow_two]
  have hdiv : a * Q ^ e ∣ (L * Q) ^ 2 := by
    rw [Nat.mul_pow]
    exact Nat.mul_dvd_mul had' hpow
  have hpmod : p ≡ u.val [MOD k] := (Nat.mod_modEq p k).symm
  have hqmod : Q ≡ u.val [MOD k] := (show Q ≡ p [MOD k] from hQ).trans hpmod
  have hm := hqmod.mul_left L
  have hd := (hqmod.pow e).mul_left a
  rcases Bool.or_eq_true_iff.mp heq with h | h
  · exact Or.inl ⟨_, hdiv, Nat.dvd_of_mod_eq_zero (Eq.trans (hm.add hd) (beq_iff_eq.mp h))⟩
  · exact Or.inr ⟨_, hdiv, Nat.dvd_of_mod_eq_zero (Eq.trans ((hpmod.mul hm).add hd) (beq_iff_eq.mp h))⟩

/-- On p+k=5LQ with Q=p modulo k, an accepted residue yields three fractions
with first denominator LQ. The table and coprimality can be reused at any offset. -/
theorem fixed_pivot_of_table {k L p Q : ℕ} {exceptional : List ℕ} (hp : p.Prime)
    (hk : 0 < k) (hlt : k < p) (hpos : 0 < L * Q) (hnum : 5 * (L * Q) = p + k)
    (hQ : Q % k = p % k) (htable : residueTable k L exceptional = true)
    (hout : p % k ∉ exceptional) :
    ∃ y z : ℕ, 0 < y ∧ 0 < z ∧
      5 * (L * Q) * y * z = p * ((L * Q) * y + (L * Q) * z + y * z) := by
  have hcp : p.Coprime k := hp.coprime_iff_not_dvd.mpr fun hd => (Nat.not_le_of_lt hlt) (Nat.le_of_dvd hk hd)
  have hcm : k.Coprime (L * Q) := by
    let g := k.gcd (L * Q)
    have hgk : g ∣ k := Nat.gcd_dvd_left _ _
    have hgm : g ∣ L * Q := Nat.gcd_dvd_right _ _
    have hgp : g ∣ p := by
      have hd : g ∣ p + k := hnum ▸ Nat.dvd_mul_left_of_dvd hgm 5
      simpa using Nat.dvd_sub hd hgk
    have h1 : g ∣ 1 := hcp ▸ Nat.dvd_gcd hgp hgk
    exact Nat.dvd_one.mp h1
  exact (fixed_denominator_iff hp hk hpos hcp.symm hcm hnum).mpr (two_targets hk htable hout hQ)

def exceptional19 : List ℕ := [1, 2, 4, 5, 7, 8, 10, 11, 12]
def exceptional29 : List ℕ := [1, 2, 4, 5, 6, 7, 8, 11, 15, 18, 21, 22, 25]

private theorem table19 : residueTable 19 4 exceptional19 = true := by decide +kernel
private theorem table29 : residueTable 29 6 exceptional29 = true := by decide +kernel

theorem fixed19 {p : ℕ} (hp : p.Prime) (hp0 : p % 278460 = 1) (hout : p % 19 ∉ exceptional19) :
    let M := (p + 19) / 5
    ∃ y z : ℕ, 0 < y ∧ 0 < z ∧ 5 * M * y * z = p * (M * y + M * z + y * z) := by
  let Q := (p + 19) / 20
  have eq : (p + 19) / 5 = 4 * Q := by dsimp [Q]; omega
  dsimp only
  rw [eq]
  have := hp.two_le
  apply fixed_pivot_of_table hp (by decide : 0 < 19) (by omega) (by dsimp [Q]; omega)
    (by dsimp [Q]; omega) (by dsimp [Q]; omega) table19 hout

theorem fixed29 {p : ℕ} (hp : p.Prime) (hp0 : p % 278460 = 1) (hout : p % 29 ∉ exceptional29) :
    let M := (p + 29) / 5
    ∃ y z : ℕ, 0 < y ∧ 0 < z ∧ 5 * M * y * z = p * (M * y + M * z + y * z) := by
  let Q := (p + 29) / 30
  have eq : (p + 29) / 5 = 6 * Q := by dsimp [Q]; omega
  dsimp only
  rw [eq]
  have := hp.two_le
  apply fixed_pivot_of_table hp (by decide : 0 < 29) (by omega) (by dsimp [Q]; omega)
    (by dsimp [Q]; omega) (by dsimp [Q]; omega) table29 hout

#print axioms fixed19
#print axioms fixed29

end SierpinskiPivotResidues
