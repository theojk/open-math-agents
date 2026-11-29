import SierpinskiPivotResidues
import SierpinskiTwelveQuotients
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-! Four of the nine exceptional residues for the fixed gap 19 can be removed
using two quotient tests and two positive Type II certificates. The same
divisor construction gives a certificate on a separate progression modulo 23. -/

namespace SierpinskiFiveResidues

open SierpinskiEgyptianFractionConjecture (HasSierpinskiDecomposition)
open SierpinskiPrimeNormalForm (Decomposition hasSierpinskiDecomposition_iff_decomposition)
open SierpinskiTwelveQuotients (TwelveQuotientsNeutral decomposition_of_not_twelveQuotientsNeutral)

/-- The exact quotients from an offset divisor give three positive denominators. -/
def PositiveOffsetCertificate (p r h d : ℕ) : Prop :=
  let s := (h * p + r) / d
  let w := (d + 1) / (5 * r * h)
  let k := (r + s) / h
  0 < s ∧ 0 < w ∧ 0 < k ∧ r + s = k * h ∧ 5 * w * r * s = p + k ∧
    0 < w * r * s ∧ 0 < p * w * h * r ∧ 0 < p * w * h * s ∧
    (5 : ℚ) / p = 1 / ((w * r * s : ℕ) : ℚ) + 1 / ((p * w * h * r : ℕ) : ℚ) +
      1 / ((p * w * h * s : ℕ) : ℚ)

theorem positive_certificate_of_offset_divisor {p r h d : ℕ}
    (hp : 0 < p) (hr : 0 < r) (hh : 0 < h)
    (hd : d ∣ h * p + r) (hw : 5 * r * h ∣ d + 1) :
    PositiveOffsetCertificate p r h d := by
  let s := (h * p + r) / d
  let w := (d + 1) / (5 * r * h)
  let k := (r + s) / h
  have hds : d * s = h * p + r := Nat.mul_div_cancel' hd
  have hws : 5 * r * h * w = d + 1 := Nat.mul_div_cancel' hw
  have hs : 0 < s := Nat.pos_of_ne_zero fun hzero => by
    simp [hzero] at hds
    omega
  have hwpos : 0 < w := Nat.pos_of_ne_zero fun hzero => by simp [hzero] at hws
  have hbal : h * (5 * w * r * s) = h * p + (r + s) := by
    calc
      _ = (5 * r * h * w) * s := by ring1
      _ = d * s + s := by rw [hws]; ring1
      _ = _ := by rw [hds]; ring1
  have hsum_dvd : h ∣ r + s :=
    (Nat.dvd_add_iff_right (Nat.dvd_mul_right h p)).mpr
      (hbal ▸ Nat.dvd_mul_right h (5 * w * r * s))
  have hsum : r + s = k * h := by
    rw [Nat.mul_comm k h]
    exact (Nat.mul_div_cancel' hsum_dvd).symm
  have hk : 0 < k := Nat.pos_of_ne_zero fun hzero => by
    simp [hzero] at hsum
    omega
  have he : 5 * w * r * s = p + k := by
    apply Nat.mul_left_cancel hh
    rw [hbal, hsum]
    ring1
  let x := w * r * s
  let y := p * w * h * r
  let z := p * w * h * s
  have hx : 0 < x := by dsimp [x]; positivity
  have hy : 0 < y := by dsimp [y]; positivity
  have hz : 0 < z := by dsimp [z]; positivity
  refine ⟨hs, hwpos, hk, hsum, he, hx, hy, hz, ?_⟩
  have hclear : 5 * x * y * z = p * (y * z + x * z + x * y) := by
    dsimp [x, y, z]
    calc
      _ = (p * p * w * w * h * r * s) * (h * (5 * w * r * s)) := by ring1
      _ = (p * p * w * w * h * r * s) * (h * p + (r + s)) := by rw [hbal]
      _ = _ := by ring1
  have hcast : (5 : ℚ) * x * y * z = (p : ℚ) * ((y : ℚ) * z + x * z + x * y) := by
    exact_mod_cast hclear
  have hpq : (p : ℚ) ≠ 0 := by positivity
  have hxq : (x : ℚ) ≠ 0 := by positivity
  have hyq : (y : ℚ) ≠ 0 := by positivity
  have hzq : (z : ℚ) ≠ 0 := by positivity
  change (5 : ℚ) / p = 1 / (x : ℚ) + 1 / (y : ℚ) + 1 / (z : ℚ)
  field_simp [hpq, hxq, hyq, hzq]
  linear_combination hcast

theorem hasSierpinskiDecomposition_of_positiveOffsetCertificate {p r h d : ℕ}
    (hc : PositiveOffsetCertificate p r h d) :
    HasSierpinskiDecomposition p := by
  dsimp only [PositiveOffsetCertificate] at hc
  obtain ⟨_, _, _, _, _, hx, hy, hz, he⟩ := hc
  exact ⟨_, _, _, hx, hy, hz, he⟩

theorem positive_certificate_mod19_eight {p : ℕ} (hb : p % 278460 = 1)
    (hp19 : p % 19 = 8) : PositiveOffsetCertificate p 5 16 399 := by
  have hp21 : p % 21 = 1 := by
    simpa only [hb] using (Nat.mod_mod_of_dvd p (by decide : 21 ∣ 278460)).symm
  have hd : 399 ∣ 16 * p + 5 :=
    (show Nat.Coprime 21 19 by decide).mul_dvd_of_dvd_of_dvd
      (Nat.dvd_of_mod_eq_zero (by omega)) (Nat.dvd_of_mod_eq_zero (by omega))
  exact positive_certificate_of_offset_divisor (by omega) (by decide) (by decide) hd (by decide)

theorem positive_certificate_mod19_twelve {p : ℕ} (hb : p % 278460 = 1)
    (hp19 : p % 19 = 12) : PositiveOffsetCertificate p 16 5 399 := by
  have hp21 : p % 21 = 1 := by
    simpa only [hb] using (Nat.mod_mod_of_dvd p (by decide : 21 ∣ 278460)).symm
  have hd : 399 ∣ 5 * p + 16 :=
    (show Nat.Coprime 21 19 by decide).mul_dvd_of_dvd_of_dvd
      (Nat.dvd_of_mod_eq_zero (by omega)) (Nat.dvd_of_mod_eq_zero (by omega))
  exact positive_certificate_of_offset_divisor (by omega) (by decide) (by decide) hd (by decide)

theorem positive_certificate_index_mod23_twelve {t : ℕ} (ht : t % 23 = 12) :
    PositiveOffsetCertificate (1 + 278460 * t) 10 3 299 := by
  have hd : 299 ∣ 3 * (1 + 278460 * t) + 10 := ⟨33527 + 64260 * (t / 23), by omega⟩
  exact positive_certificate_of_offset_divisor (by omega) (by decide) (by decide) hd (by decide)

private theorem nineteen_dvd_offset14_typeI {p : ℕ} (hb : p % 278460 = 1)
    (hp19 : p % 19 = 4) : 19 ∣ (14 * p + 1) / 15 := by
  have hp15 : p % 15 = 1 := by
    simpa only [hb] using (Nat.mod_mod_of_dvd p (by decide : 15 ∣ 278460)).symm
  have h15 : 15 ∣ 14 * p + 1 := Nat.dvd_of_mod_eq_zero (by omega)
  apply (show Nat.Coprime 19 15 by decide).dvd_of_dvd_mul_left
  rw [Nat.mul_div_cancel' h15]
  exact Nat.dvd_of_mod_eq_zero (by omega)

private theorem nineteen_dvd_offset14_typeII {p : ℕ} (hb : p % 278460 = 1)
    (hp19 : p % 19 = 5) : 19 ∣ (p + 14) / 15 := by
  have hp15 : p % 15 = 1 := by
    simpa only [hb] using (Nat.mod_mod_of_dvd p (by decide : 15 ∣ 278460)).symm
  have h15 : 15 ∣ p + 14 := Nat.dvd_of_mod_eq_zero (by omega)
  apply (show Nat.Coprime 19 15 by decide).dvd_of_dvd_mul_left
  rw [Nat.mul_div_cancel' h15]
  exact Nat.dvd_of_mod_eq_zero (by omega)

/-- Any counterexample in the base progression lies in five residue classes modulo 19. -/
theorem mod19_mem_of_no_decomposition {p : ℕ} (hp : p.Prime) (hb : p % 278460 = 1)
    (hno : ¬ HasSierpinskiDecomposition p) : p % 19 ∈ ([1, 2, 7, 10, 11] : List ℕ) := by
  have hex : p % 19 ∈ SierpinskiPivotResidues.exceptional19 := by
    by_contra hout
    obtain ⟨y, z, hy, hz, he⟩ := SierpinskiPivotResidues.fixed19 hp hb hout
    apply hno ((hasSierpinskiDecomposition_iff_decomposition hp.pos).mpr ?_)
    exact ⟨(p + 19) / 5, y, z, by omega, hy, hz, by
      simpa only [Decomposition, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using he⟩
  have hn : TwelveQuotientsNeutral p := by
    by_contra h
    exact hno (decomposition_of_not_twelveQuotientsNeutral hp hb h)
  obtain ⟨_, _, _, _, _, hII, hI⟩ := hn
  have h19 : (19 : ℕ) % 7 ≠ 1 := by decide
  have h4 : p % 19 ≠ 4 := fun h =>
    h19 (hI 19 (by decide) (nineteen_dvd_offset14_typeI hb h))
  have h5 : p % 19 ≠ 5 := fun h =>
    h19 (hII 19 (by decide) (nineteen_dvd_offset14_typeII hb h))
  have h8 : p % 19 ≠ 8 := fun h => hno
    (hasSierpinskiDecomposition_of_positiveOffsetCertificate (positive_certificate_mod19_eight hb h))
  have h12 : p % 19 ≠ 12 := fun h => hno
    (hasSierpinskiDecomposition_of_positiveOffsetCertificate (positive_certificate_mod19_twelve hb h))
  simpa [SierpinskiPivotResidues.exceptional19, h4, h5, h8, h12] using hex

#print axioms positive_certificate_index_mod23_twelve
#print axioms mod19_mem_of_no_decomposition

end SierpinskiFiveResidues
