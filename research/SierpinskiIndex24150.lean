import SierpinskiIndex4830Arithmetic
import SierpinskiSemiprimeRow

/-! Six global Type I rows reduce the 82 modulo-4830 classes to 64, then
reduce their five lifts to 260 modulo 24150. -/

namespace SierpinskiIndex24150

set_option maxRecDepth 8192

open SierpinskiFiveCofactor (NormalForm)
open SierpinskiSemiprimeIndexCover (Row)

private def row35_30 : Row :=
  ⟨35, 30, true, [334154, 389844], [56968490191, 132926071356, 77539971600],
    [11393764869, 26585292240, 15507994320], [5], [1]⟩

private def row35_23 : Row :=
  ⟨35, 23, true, [256195, 389844], [5581025950, 16985338656, 12923328600],
    [1116256429, 3397145700, 2584665720], [5], [1]⟩

private def row25_8 : Row :=
  ⟨25, 8, true, [15], [172274, 538356], [29], [5941, 18564], [5]⟩

-- The earlier Type I certificate with (r, w, k) = (25, 2, 329).
private def row25_13 : Row :=
  ⟨25, 13, true, [25], [4763895, 9161334], [329], [14480, 27846], [2]⟩

private def row25_18 : Row :=
  ⟨25, 18, true, [325], [397898, 552636], [129], [3087, 4284], [1]⟩

private def row25_23 : Row :=
  ⟨25, 23, true, [50], [764280, 830739], [179], [4270, 4641], [6]⟩

-- The coefficients come from sierpinski_check_global345.interpolate_row.
private def rows : List Row := [row35_30, row35_23, row25_8, row25_13, row25_18, row25_23]

private theorem rows_valid : ∀ row ∈ rows, row.Valid 278460 := by
  decide +kernel

abbrev HitsMod35 (t : ℕ) : Prop := t % 35 = 23 ∨ t % 35 = 30

abbrev HitsMod25 (t : ℕ) : Prop := t % 25 = 8 ∨ t % 25 = 13 ∨ t % 25 = 18 ∨ t % 25 = 23

/-- An index where one of the six Type I certificates applies. -/
abbrev Hits (t : ℕ) : Prop := HitsMod35 t ∨ HitsMod25 t

theorem normalForm_of_hit {t : ℕ} (h : Hits t) : NormalForm (1 + 278460 * t) := by
  rcases h with (h | h) | (h | h | h | h)
  · exact Row.sound_of_mod (rows_valid row35_23 (by simp [rows])) h
  · exact Row.sound_of_mod (rows_valid row35_30 (by simp [rows])) h
  · exact Row.sound_of_mod (rows_valid row25_8 (by simp [rows])) h
  · exact Row.sound_of_mod (rows_valid row25_13 (by simp [rows])) h
  · exact Row.sound_of_mod (rows_valid row25_18 (by simp [rows])) h
  · exact Row.sound_of_mod (rows_valid row25_23 (by simp [rows])) h

/-- Representatives modulo 4830 after the two modulo-35 rows. -/
def remainingResidues4830 : Finset ℕ :=
  SierpinskiIndex4830Reduction.remainingResidues.filter (fun r => ¬ HitsMod35 r)

theorem card_remainingResidues4830 : remainingResidues4830.card = 64 := by
  decide +kernel

private theorem lt_of_mem_remainingResidues4830 {r : ℕ} (hr : r ∈ remainingResidues4830) :
    r < 4830 :=
  (SierpinskiIndex4830Reduction.mem_remainingResidues_iff_base.mp (Finset.mem_filter.mp hr).1).1

private def lift (p : ℕ × ℕ) : ℕ := p.1 + 4830 * p.2

private def survivingLifts : Finset (ℕ × ℕ) :=
  (remainingResidues4830.product (Finset.range 5)).filter (fun p => ¬ HitsMod25 (lift p))

private theorem mem_survivingLifts {p : ℕ × ℕ} :
    p ∈ survivingLifts ↔ p.1 ∈ remainingResidues4830 ∧ p.2 < 5 ∧ ¬ HitsMod25 (lift p) := by
  rw [survivingLifts, Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product,
    Finset.mem_range, and_assoc]

/-- Representatives modulo 24150 after the four modulo-25 rows. -/
def remainingResidues : Finset ℕ := survivingLifts.image lift

private theorem lift_components {p : ℕ × ℕ} (hp : p.1 < 4830) :
    (lift p % 4830, lift p / 4830) = p := by
  apply Prod.ext
  · exact (Nat.add_mul_mod_self_left _ _ _).trans (Nat.mod_eq_of_lt hp)
  · change (p.1 + 4830 * p.2) / 4830 = p.2
    rw [Nat.add_mul_div_left _ _ (by decide : 0 < 4830), Nat.div_eq_of_lt hp, Nat.zero_add]

theorem card_remainingResidues : remainingResidues.card = 260 := by
  rw [remainingResidues, Finset.card_image_of_injOn]
  · decide +kernel
  · intro a ha b hb hab
    have ha' := lt_of_mem_remainingResidues4830 (mem_survivingLifts.mp ha).1
    have hb' := lt_of_mem_remainingResidues4830 (mem_survivingLifts.mp hb).1
    calc
      a = (lift a % 4830, lift a / 4830) := (lift_components ha').symm
      _ = (lift b % 4830, lift b / 4830) := by rw [hab]
      _ = b := lift_components hb'

theorem mem_remainingResidues_iff {r : ℕ} :
    r ∈ remainingResidues ↔ r < 24150 ∧ r % 4830 ∈ remainingResidues4830 ∧ ¬ HitsMod25 r := by
  rw [remainingResidues, Finset.mem_image]
  constructor
  · intro hr
    obtain ⟨p, hp, rfl⟩ := hr
    obtain ⟨ha, hk, h25⟩ := mem_survivingLifts.mp hp
    have ha' := lt_of_mem_remainingResidues4830 ha
    have hmod : lift p % 4830 = p.1 := congrArg Prod.fst (lift_components ha')
    refine ⟨?_, ?_, h25⟩
    · unfold lift
      omega
    · rwa [hmod]
  · rintro ⟨hr, ha, h25⟩
    have hlift : lift (r % 4830, r / 4830) = r := Nat.mod_add_div r 4830
    exact ⟨(r % 4830, r / 4830), mem_survivingLifts.mpr ⟨ha, by omega, by rwa [hlift]⟩, hlift⟩

/-- The strengthened restriction on the index of a counterexample. -/
def IndexResidue (t : ℕ) : Prop := t % 24150 ∈ remainingResidues

instance (t : ℕ) : Decidable (IndexResidue t) :=
  inferInstanceAs (Decidable (t % 24150 ∈ remainingResidues))

theorem indexResidue_iff {t : ℕ} :
    IndexResidue t ↔ SierpinskiIndex4830Reduction.IndexResidue t ∧ ¬ Hits t := by
  rw [IndexResidue, mem_remainingResidues_iff (r := t % 24150)]
  simp only [Nat.mod_lt t (by decide : 0 < 24150), true_and,
    Nat.mod_mod_of_dvd t (by decide : 4830 ∣ 24150),
    SierpinskiIndex4830Reduction.IndexResidue, remainingResidues4830, Finset.mem_filter,
    Hits, HitsMod35, HitsMod25, Nat.mod_mod_of_dvd t (by decide : 35 ∣ 4830),
    Nat.mod_mod_of_dvd t (by decide : 25 ∣ 24150), not_or, and_assoc]

#print axioms normalForm_of_hit
#print axioms card_remainingResidues4830
#print axioms card_remainingResidues
#print axioms indexResidue_iff

end SierpinskiIndex24150
