import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A resultant obstruction for Type I witnesses with large `Q`. -/

namespace SierpinskiTypeIResultant

/-- Eliminating `Q` from the Type I divisor gives a second divisibility. -/
theorem resultant_dvd {a w h j Q : ℤ}
    (hd : (5 * w * h * j - 20 * a) * Q + (5 * w * h ^ 2 + 16) ∣
      5 * w * (h + j * Q) ^ 2 + 16) :
    (5 * w * h * j - 20 * a) * Q + (5 * w * h ^ 2 + 16) ∣
      5 * w * (20 * a * h + 16 * j) ^ 2 + 16 * (5 * w * h * j - 20 * a) ^ 2 := by
  let B := 5 * w * h * j - 20 * a
  let C := 5 * w * h ^ 2 + 16
  let D := B * Q + C
  let T := 20 * a * h + 16 * j
  change D ∣ 5 * w * (h + j * Q) ^ 2 + 16 at hd
  change D ∣ 5 * w * T ^ 2 + 16 * B ^ 2
  have hreduce : B * (h + j * Q) = j * D - T := by
    dsimp [B, C, D, T]
    ring
  have hresultant : 5 * w * T ^ 2 + 16 * B ^ 2 =
      B ^ 2 * (5 * w * (h + j * Q) ^ 2 + 16) - D * (5 * w * (j ^ 2 * D - 2 * j * T)) := by
    calc
      _ = 5 * w * (j * D - T) ^ 2 + 16 * B ^ 2 -
          D * (5 * w * (j ^ 2 * D - 2 * j * T)) := by ring
      _ = _ := by rw [← hreduce]; ring
  rw [hresultant]
  exact dvd_sub (dvd_mul_of_dvd_right hd _) (dvd_mul_right _ _)

/-- The Type I equations force the coefficient of `Q` in `4 * f` to vanish
when `Q > 1000000 * a ^ 4`. -/
theorem coefficient_eq_zero_of_large_Q {a w h j Q r f k : ℤ}
    (ha : 0 < a) (hw : 0 < w) (hh : 0 < h) (hj : 0 < j) (hf : 0 < f)
    (hr_eq : 4 * r = h + j * Q)
    (hf_eq : 4 * f = (5 * w * h * j - 20 * a) * Q + 5 * w * h ^ 2 + 16)
    (hfk : f * k = 5 * w * r ^ 2 + 1)
    (hwh : w * h ≤ 12 * a) (hwhj : w * h * j ≤ 12 * a)
    (hQ : 1000000 * a ^ 4 < Q) :
    5 * w * h * j = 20 * a := by
  let B := 5 * w * h * j - 20 * a
  let C := 5 * w * h ^ 2 + 16
  let D := B * Q + C
  let T := 20 * a * h + 16 * j
  let R := 5 * w * T ^ 2 + 16 * B ^ 2
  have hD_eq : 4 * f = D := by simpa only [D, B, C, add_assoc] using hf_eq
  have hDpos : 0 < D := hD_eq ▸ (by positivity : 0 < 4 * f)
  have hdiv : D ∣ 5 * w * (h + j * Q) ^ 2 + 16 := by
    refine ⟨4 * k, ?_⟩
    rw [← hr_eq, ← hD_eq]
    calc
      _ = 16 * (5 * w * r ^ 2 + 1) := by ring
      _ = _ := by rw [← hfk]; ring
  have hRdiv : D ∣ R := resultant_dvd hdiv
  have ha1 : 1 ≤ a := by omega
  have ha2 : 1 ≤ a ^ 2 := by
    simpa using (pow_le_pow_left₀ (by decide : (0 : ℤ) ≤ 1) ha1 2)
  have ha24 : a ^ 2 ≤ a ^ 4 := by
    calc
      a ^ 2 = 1 * a ^ 2 := by simp
      _ ≤ a ^ 2 * a ^ 2 := mul_le_mul_of_nonneg_right ha2 (sq_nonneg a)
      _ = a ^ 4 := by ring
  have hw1 : 1 ≤ w := by omega
  have hh1 : 1 ≤ h := by omega
  have hQpos : 0 < Q := lt_of_le_of_lt (by positivity) hQ
  have hCpos : 0 < C := by dsimp [C]; positivity
  have hh12 : h ≤ 12 * a := by
    calc
      h ≤ w * h := by simpa using mul_le_mul_of_nonneg_right hw1 hh.le
      _ ≤ 12 * a := hwh
  have hCbound : C ≤ 720 * a ^ 2 + 16 := by
    calc
      C = 5 * ((w * h) * h) + 16 := by dsimp [C]; ring
      _ ≤ 5 * ((12 * a) * (12 * a)) + 16 := by
        have hprod := mul_le_mul hwh hh12 hh.le (by positivity : 0 ≤ 12 * a)
        linarith only [hprod]
      _ = 720 * a ^ 2 + 16 := by ring
  have hCQ : C < Q := by linarith only [hCbound, ha2, ha24, hQ]
  have hwj : w * j ≤ 12 * a := by
    calc
      w * j ≤ h * (w * j) := by
        simpa using mul_le_mul_of_nonneg_right hh1 (by positivity : 0 ≤ w * j)
      _ = w * h * j := by ring
      _ ≤ 12 * a := hwhj
  have hTpos : 0 < T := by dsimp [T]; positivity
  have hwT : w * T ≤ 432 * a ^ 2 := by
    have hfirst := mul_le_mul_of_nonneg_left hwh (by positivity : 0 ≤ 20 * a)
    calc
      w * T = (20 * a) * (w * h) + 16 * (w * j) := by dsimp [T]; ring
      _ ≤ 240 * a ^ 2 + 192 * a := by nlinarith only [hfirst, hwj]
      _ ≤ 432 * a ^ 2 := by
        have ha12 : a ≤ a ^ 2 := by
          calc
            a = 1 * a := by simp
            _ ≤ a * a := mul_le_mul_of_nonneg_right ha1 ha.le
            _ = a ^ 2 := by ring
        linarith only [ha12]
  have hTbound : T ≤ 432 * a ^ 2 := by
    have hle : T ≤ w * T := by simpa using mul_le_mul_of_nonneg_right hw1 hTpos.le
    exact hle.trans hwT
  have hwTsq : w * T ^ 2 ≤ (432 * a ^ 2) ^ 2 := by
    calc
      w * T ^ 2 = (w * T) * T := by ring
      _ ≤ (432 * a ^ 2) * (432 * a ^ 2) := mul_le_mul hwT hTbound hTpos.le (by positivity)
      _ = (432 * a ^ 2) ^ 2 := by ring
  have hBlo : -40 * a ≤ B := by
    dsimp [B]
    have hprod : 0 ≤ w * h * j := by positivity
    linarith only [hprod, ha]
  have hBhi : B ≤ 40 * a := by dsimp [B]; linarith only [hwhj]
  have hBsq : B ^ 2 ≤ 1600 * a ^ 2 := by
    have hprod := mul_nonneg (sub_nonneg.mpr hBhi) (show 0 ≤ 40 * a + B by linarith only [hBlo])
    nlinarith only [hprod]
  have hRbound : R ≤ 1000000 * a ^ 4 := by
    dsimp only [R]
    nlinarith only [hwTsq, hBsq, ha24, sq_nonneg (a ^ 2)]
  have hRpos : 0 < R := by dsimp only [R]; positivity
  have hBzero : B = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · have hle : B ≤ -1 := by omega
      have hprod := mul_le_mul_of_nonneg_right hle hQpos.le
      have hDneg : D < 0 := by dsimp only [D]; linarith only [hprod, hCQ]
      exact (not_lt_of_ge hDpos.le) hDneg
    · have hle : 1 ≤ B := by omega
      have hprod := mul_le_mul_of_nonneg_right hle hQpos.le
      have hQD : Q < D := by dsimp only [D]; linarith only [hprod, hCpos]
      have hDR : D ≤ R := Int.le_of_dvd hRpos hRdiv
      exact (not_lt_of_ge hDR) ((hRbound.trans_lt hQ).trans hQD)
  exact sub_eq_zero.mp hBzero

#print axioms resultant_dvd
#print axioms coefficient_eq_zero_of_large_Q

end SierpinskiTypeIResultant
