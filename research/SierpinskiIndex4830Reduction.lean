import Mathlib.Data.Finset.Prod
import SierpinskiIndex345Reduction
import SierpinskiOddSeven

/-! The twelve classes modulo 345, after applying the five global rows in
`SierpinskiOddSeven`, leave 82 classes modulo 4830 for the official H2. -/

namespace SierpinskiIndex4830Reduction

open SierpinskiEgyptianFractionConjecture (HasSierpinskiDecomposition)
open OMA.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R1 (H2)

private def baseResidues : Finset ℕ :=
  ([0, 20, 23, 87, 115, 135, 138, 207, 230, 250, 253, 342] : List ℕ).toFinset

private theorem mem_baseResidues_iff (t : ℕ) :
    t % 345 ∈ baseResidues ↔ SierpinskiIndex345Reduction.IndexResidue t := by
  simp only [baseResidues, List.mem_toFinset, SierpinskiIndex345Reduction.IndexResidue]

private theorem baseResidue_lt : ∀ a ∈ baseResidues, a < 345 := by
  decide +kernel

private abbrev MatchesRow (r : ℕ) : Prop :=
  r % 7 ∈ ([3, 4, 5] : List ℕ) ∨ r % 14 = 1 ∨ r % 805 = 317

private def lift (p : ℕ × ℕ) : ℕ := p.1 + 345 * p.2

private def survivingLifts : Finset (ℕ × ℕ) :=
  (baseResidues.product (Finset.range 14)).filter (fun p => ¬ MatchesRow (lift p))

/-- Representatives in `[0, 4830)` obtained from the twelve classes by excluding the five rows. -/
def remainingResidues : Finset ℕ := survivingLifts.image lift

private theorem lift_components {p : ℕ × ℕ} (hp : p.1 < 345) :
    (lift p % 345, lift p / 345) = p := by
  apply Prod.ext
  · exact (Nat.add_mul_mod_self_left _ _ _).trans (Nat.mod_eq_of_lt hp)
  · change (p.1 + 345 * p.2) / 345 = p.2
    rw [Nat.add_mul_div_left _ _ (by decide : 0 < 345), Nat.div_eq_of_lt hp, Nat.zero_add]

/-- Exactly 82 distinct lifts survive the five rows. -/
theorem card_remainingResidues : remainingResidues.card = 82 := by
  rw [remainingResidues, Finset.card_image_of_injOn]
  · decide +kernel
  · intro a ha b hb hab
    have ha' := baseResidue_lt _ (Finset.mem_product.mp (Finset.mem_filter.mp ha).1).1
    have hb' := baseResidue_lt _ (Finset.mem_product.mp (Finset.mem_filter.mp hb).1).1
    calc
      a = (lift a % 345, lift a / 345) := (lift_components ha').symm
      _ = (lift b % 345, lift b / 345) := by rw [hab]
      _ = b := lift_components hb'

theorem mem_remainingResidues_iff {r : ℕ} :
    r ∈ remainingResidues ↔ r < 4830 ∧ SierpinskiIndex345Reduction.IndexResidue r ∧
      ¬ (r % 7 ∈ ([3, 4, 5] : List ℕ) ∨ r % 14 = 1 ∨ r % 805 = 317) := by
  constructor
  · intro hr
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨hpair, hrows⟩ := Finset.mem_filter.mp hp
    obtain ⟨ha, hk⟩ := Finset.mem_product.mp hpair
    have ha' := baseResidue_lt _ ha
    have hk' := Finset.mem_range.mp hk
    have hmod : lift p % 345 = p.1 := congrArg Prod.fst (lift_components ha')
    refine ⟨?_, (mem_baseResidues_iff _).mp ?_, hrows⟩
    · unfold lift
      omega
    · rwa [hmod]
  · rintro ⟨hr, ha, hrows⟩
    have hlift : lift (r % 345, r / 345) = r := Nat.mod_add_div r 345
    refine Finset.mem_image.mpr ⟨(r % 345, r / 345), Finset.mem_filter.mpr ⟨?_, ?_⟩, hlift⟩
    · exact Finset.mem_product.mpr
        ⟨(mem_baseResidues_iff _).mpr ha, Finset.mem_range.mpr (by omega)⟩
    · rwa [hlift]

/-- The computable restriction on an index `t` via its representative modulo 4830. -/
def IndexResidue (t : ℕ) : Prop := t % 4830 ∈ remainingResidues

instance (t : ℕ) : Decidable (IndexResidue t) :=
  inferInstanceAs (Decidable (t % 4830 ∈ remainingResidues))

theorem indexResidue_iff {t : ℕ} :
    IndexResidue t ↔ SierpinskiIndex345Reduction.IndexResidue t ∧
      ¬ (t % 7 ∈ ([3, 4, 5] : List ℕ) ∨ t % 14 = 1 ∨ t % 805 = 317) := by
  rw [IndexResidue, mem_remainingResidues_iff]
  simp only [Nat.mod_lt t (by decide : 0 < 4830), true_and,
    SierpinskiIndex345Reduction.IndexResidue,
    Nat.mod_mod_of_dvd t (by decide : 345 ∣ 4830),
    Nat.mod_mod_of_dvd t (by decide : 7 ∣ 4830),
    Nat.mod_mod_of_dvd t (by decide : 14 ∣ 4830),
    Nat.mod_mod_of_dvd t (by decide : 805 ∣ 4830)]

theorem residue_of_no_decomposition {t : ℕ} (hp : (1 + 278460 * t).Prime)
    (hno : ¬ HasSierpinskiDecomposition (1 + 278460 * t)) : IndexResidue t := by
  refine indexResidue_iff.mpr
    ⟨SierpinskiIndex345Reduction.residue_of_no_decomposition hp hno, ?_⟩
  intro hr
  exact hno ((SierpinskiPrimeNormalForm.hasSierpinskiDecomposition_iff_decomposition hp.pos).mpr
    (SierpinskiPrimeNormalForm.decomposition_of_normalForm hp.pos
      (SierpinskiOddSeven.normalForm_of_row hr)))

/-- H2 restricted to the 82 classes modulo 4830, with its earlier hypotheses. -/
theorem h2_iff_remaining_residues :
    H2 ↔ ∀ t : ℕ, (1 + 278460 * t).Prime → ¬ ((1 + 278460 * t + 4) / 5).Prime →
      SierpinskiTwelveQuotients.TwelveQuotientsNeutral (1 + 278460 * t) →
      4 ≤ t.primeFactorsList.length → SierpinskiPairSupport.HasMinimalTriple t →
      IndexResidue t → HasSierpinskiDecomposition (1 + 278460 * t) := by
  rw [SierpinskiIndex345Reduction.h2_iff_twelve_classes]
  constructor
  · intro h t hp hc hn h4 hs hr
    exact h t hp hc hn h4 hs (indexResidue_iff.mp hr).1
  · intro h t hp hc hn h4 hs _
    by_contra hf
    exact hf (h t hp hc hn h4 hs (residue_of_no_decomposition hp hf))

#print axioms card_remainingResidues
#print axioms residue_of_no_decomposition
#print axioms h2_iff_remaining_residues

end SierpinskiIndex4830Reduction
