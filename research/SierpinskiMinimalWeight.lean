import Mathlib.Algebra.Group.Nat.Units
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.ModEq

/-! Descent on the weight in a positive factorization with a divisible sum. -/

namespace SierpinskiMinimalWeight

/-- A witness for `n = w * r * s` with positive factors and `k ∣ r + s`. -/
structure Witness (n k w r s : ℕ) : Prop where
  weight_pos : 0 < w
  left_pos : 0 < r
  right_pos : 0 < s
  factorization : n = w * r * s
  sum_dvd : k ∣ r + s

/-- A weight is admissible if it occurs in a witness for `n`, `k`. -/
def AdmissibleWeight (n k w : ℕ) : Prop :=
  ∃ r s, Witness n k w r s

theorem AdmissibleWeight.pos {n k w : ℕ} (h : AdmissibleWeight n k w) : 0 < w := by
  obtain ⟨_, _, witness⟩ := h
  exact witness.weight_pos

/-- An admissible weight that is at most every admissible weight for the same `n`, `k`. -/
def IsMinimumWeight (n k w : ℕ) : Prop :=
  AdmissibleWeight n k w ∧ ∀ w', AdmissibleWeight n k w' → w ≤ w'

/-- Congruent factors of a weight can be moved into the two factors of the witness. -/
theorem Witness.absorb {n k w r s a b c : ℕ} (h : Witness n k w r s)
    (hw : w = a * b * c) (hab : Nat.ModEq k a b) : Witness n k c (a * r) (b * s) := by
  subst w
  obtain ⟨hw, hr, hs, hn, hsum⟩ := h
  have hab_pos := Nat.pos_of_mul_pos_right hw
  refine ⟨Nat.pos_of_mul_pos_left hw,
    Nat.mul_pos (Nat.pos_of_mul_pos_right hab_pos) hr,
    Nat.mul_pos (Nat.pos_of_mul_pos_left hab_pos) hs, ?_, ?_⟩
  · simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hn
  · have hcongr : Nat.ModEq k (a * r + b * s) (b * r + b * s) :=
      (hab.mul_right r).add (Nat.ModEq.refl _)
    apply (hcongr.dvd_iff (Nat.dvd_refl k)).2
    rw [← Nat.mul_add]
    exact Nat.dvd_mul_left_of_dvd hsum b

theorem AdmissibleWeight.absorb {n k w a b c : ℕ} (h : AdmissibleWeight n k w)
    (hw : w = a * b * c) (hab : Nat.ModEq k a b) : AdmissibleWeight n k c := by
  obtain ⟨r, s, witness⟩ := h
  exact ⟨a * r, b * s, witness.absorb hw hab⟩

/-- Absorbing factors whose product exceeds one strictly reduces the weight. -/
theorem AdmissibleWeight.absorb_lt {n k w a b c : ℕ} (h : AdmissibleWeight n k w)
    (hw : w = a * b * c) (hab : Nat.ModEq k a b) (hab_gt : 1 < a * b) :
    AdmissibleWeight n k c ∧ c < w := by
  have hc := h.absorb hw hab
  refine ⟨hc, ?_⟩
  calc
    c = 1 * c := (Nat.one_mul c).symm
    _ < a * b * c := Nat.mul_lt_mul_of_pos_right hab_gt hc.pos
    _ = w := hw.symm

/-- Whenever an admissible weight exists, there is a minimum admissible weight. -/
theorem exists_minimumWeight {n k : ℕ} (h : ∃ w, AdmissibleWeight n k w) :
    ∃ w, IsMinimumWeight n k w := by
  classical
  exact ⟨Nat.find h, Nat.find_spec h, fun _ hw => Nat.find_min' h hw⟩

/-- A repeated factor greater than one could be absorbed into both sides of the sum. -/
theorem IsMinimumWeight.squarefree {n k w : ℕ} (h : IsMinimumWeight n k w) :
    Squarefree w := by
  intro a ha
  apply Nat.isUnit_iff.mpr
  by_contra hne
  obtain ⟨c, hc⟩ := ha
  have hw_pos := h.1.pos
  rw [hc] at hw_pos
  have ha_pos := Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_right hw_pos)
  have ha_gt : 1 < a := lt_of_le_of_ne ha_pos (fun heq => hne heq.symm)
  have haa_gt : 1 < a * a := Nat.one_lt_mul_iff.mpr ⟨ha_pos, ha_pos, Or.inl ha_gt⟩
  obtain ⟨hc_admissible, hcw⟩ := h.1.absorb_lt hc (Nat.ModEq.refl a) haa_gt
  exact (not_lt_of_ge (h.2 c hc_admissible)) hcw

#print axioms Witness.absorb
#print axioms exists_minimumWeight
#print axioms IsMinimumWeight.squarefree

end SierpinskiMinimalWeight
