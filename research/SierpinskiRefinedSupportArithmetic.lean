import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic

/-! Congruence certificates for the exact supports of the pair-row refinement.
We write the index as `t = s * u`, where `s` is the exact support product
among the seven small primes. -/

namespace SierpinskiRefinedSupport

/-- Product of the seven primes that occur in the exact support conditions. -/
def smallPrimeProduct : ℕ := 1009470

/-- A pair-cover row at index `(s / pair) * u`, with its projected congruence on `u`. -/
structure ProjectedRow where
  pair : ℕ
  period : ℕ
  residue : ℕ
  projectedPeriod : ℕ
  projectedResidue : ℕ

def ProjectedRow.Valid (s : ℕ) (r : ProjectedRow) : Prop :=
  r.pair * (s / r.pair) = s ∧
    r.period ∣ (s / r.pair) * r.projectedPeriod ∧
    ((s / r.pair) * r.projectedResidue) % r.period = r.residue

instance (s : ℕ) (r : ProjectedRow) : Decidable (r.Valid s) := by
  unfold ProjectedRow.Valid
  infer_instance

theorem ProjectedRow.hit {s u : ℕ} {r : ProjectedRow} (hr : r.Valid s)
    (hu : u % r.projectedPeriod = r.projectedResidue) :
    ((s / r.pair) * u) % r.period = r.residue := by
  have he := (Nat.mod_modEq u r.projectedPeriod).symm
  rw [hu] at he
  exact Eq.trans ((he.mul_left' (s / r.pair)).of_dvd hr.2.1) hr.2.2

#print axioms ProjectedRow.hit

end SierpinskiRefinedSupport
