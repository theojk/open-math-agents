import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Int.GCD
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

private theorem four_mul_f_eq {a w h j Q r f : ℤ}
    (hr_eq : 4 * r = h + j * Q)
    (hf_eq : f = 5 * w * h * r - (5 * a * Q - 4)) :
    4 * f = 5 * (w * h * j - 4 * a) * Q + (5 * w * h ^ 2 + 16) := by
  calc
    4 * f = 5 * w * h * (4 * r) - 20 * a * Q + 16 := by rw [hf_eq]; ring
    _ = _ := by rw [hr_eq]; ring

/-- Extract `L = (4 * k - 1) / Q / 5` in multiplicative form and eliminate `Q`
using the two equations for `4 * f` and `L * (4 * f)`. -/
theorem quotient_identities {a w h j Q r f k : ℤ}
    (hQ : Q ≠ 0) (hQ5 : Q.gcd 5 = 1)
    (hr_eq : 4 * r = h + j * Q)
    (hf_eq : f = 5 * w * h * r - (5 * a * Q - 4))
    (hfk : f * k = 5 * w * r ^ 2 + 1)
    (hkQ : Q ∣ 4 * k - 1) (hk5 : k % 5 = 4) :
    ∃ L : ℤ, 4 * k - 1 = Q * (5 * L) ∧ f * L = w * r * j + a ∧
      L * (4 * f) = w * j ^ 2 * Q + w * h * j + 4 * a ∧
      (4 * f) * (w * j ^ 2 - L * (5 * (w * h * j - 4 * a))) =
        80 * a ^ 2 + 16 * w * j ^ 2 := by
  obtain ⟨m, hm⟩ := hkQ
  have hfive : (5 : ℤ) ∣ Q * m := by rw [← hm]; omega
  obtain ⟨L, hL⟩ := Int.dvd_of_dvd_mul_right_of_gcd_one hfive (Int.gcd_comm Q 5 ▸ hQ5)
  have hkL : 4 * k - 1 = Q * (5 * L) := hm.trans (congrArg (Q * ·) hL)
  have hfL : f * L = w * r * j + a := by
    apply mul_left_cancel₀ (mul_ne_zero (by decide : (5 : ℤ) ≠ 0) hQ)
    calc
      (5 * Q) * (f * L) = f * (4 * k - 1) := by rw [hkL]; ring
      _ = 4 * (f * k) - f := by ring
      _ = 5 * w * r * (4 * r - h) + 5 * a * Q := by rw [hfk, hf_eq]; ring
      _ = (5 * Q) * (w * r * j + a) := by rw [hr_eq]; ring
  have hLD : L * (4 * f) = w * j ^ 2 * Q + w * h * j + 4 * a := by
    calc
      L * (4 * f) = 4 * (f * L) := by ring
      _ = w * (4 * r) * j + 4 * a := by rw [hfL]; ring
      _ = _ := by rw [hr_eq]; ring
  refine ⟨L, hkL, hfL, hLD, ?_⟩
  calc
    _ = w * j ^ 2 * (4 * f) - (5 * (w * h * j - 4 * a)) * (L * (4 * f)) := by ring
    _ = _ := by rw [hLD, four_mul_f_eq hr_eq hf_eq]; ring

/-- With `Q` coprime to `5` and the Type I quotient congruences, the coefficient
of `Q` in `4 * f` vanishes already for `Q > 200 * a^2`. -/
theorem whj_eq_four_a_of_large_Q {a w h j Q r f k : ℤ}
    (ha : 0 < a) (hw : 0 < w) (hh : 0 < h) (hj : 0 < j) (hf : 0 < f)
    (hr_eq : 4 * r = h + j * Q)
    (hf_eq : f = 5 * w * h * r - (5 * a * Q - 4))
    (hfk : f * k = 5 * w * r ^ 2 + 1)
    (hkQ : Q ∣ 4 * k - 1) (hk5 : k % 5 = 4) (hQ5 : Q.gcd 5 = 1)
    (hwhj : w * h * j ≤ 12 * a) (hQ : 200 * a ^ 2 < Q) :
    w * h * j = 4 * a := by
  let T := w * h * j
  let B := 5 * (T - 4 * a)
  let C := 5 * w * h ^ 2 + 16
  let D := 4 * f
  change T = 4 * a
  have hD_eq : D = B * Q + C := four_mul_f_eq hr_eq hf_eq
  have hDpos : 0 < D := by dsimp [D]; positivity
  have hQpos : 0 < Q := lt_of_le_of_lt (by positivity) hQ
  have ha1 : 1 ≤ a := by omega
  have ha_sq : a ≤ a ^ 2 := by
    simpa only [one_mul, pow_two] using mul_le_mul_of_nonneg_right ha1 ha.le
  rcases lt_trichotomy T (4 * a) with hlt | heq | hgt
  · have hwh : w * h ≤ T := by
      simpa only [mul_one, T] using
        mul_le_mul_of_nonneg_left (show 1 ≤ j by omega) (by positivity : 0 ≤ w * h)
    have hhwh : h ≤ w * h := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (show 1 ≤ w by omega) hh.le
    have hwh4 : w * h ≤ 4 * a := hwh.trans hlt.le
    have hprod := mul_le_mul hwh4 (hhwh.trans hwh4) hh.le (by positivity : 0 ≤ 4 * a)
    have hCbound : C ≤ 80 * a ^ 2 + 16 := by dsimp [C]; nlinarith only [hprod]
    have hCQ : C < 5 * Q := by linarith only [hCbound, hQ, ha_sq, ha1]
    have hB : B ≤ -5 := by dsimp only [B]; omega
    have hBQ := mul_le_mul_of_nonneg_right hB hQpos.le
    linarith only [hD_eq, hDpos, hCQ, hBQ]
  · exact heq
  · let e := T - 4 * a
    have he : 0 < e := sub_pos.mpr hgt
    have he1 : 1 ≤ e := by omega
    have he8 : e ≤ 8 * a := by dsimp [e, T]; omega
    have hTe : T = 4 * a + e := by dsimp only [e]; ring
    have hCpos : 0 < C := by dsimp [C]; positivity
    have hDlo : 5 * e * Q < D := by
      rw [hD_eq]
      exact lt_add_of_pos_right _ hCpos
    obtain ⟨L, _, _, _, hres⟩ := quotient_identities hQpos.ne' hQ5 hr_eq hf_eq hfk hkQ hk5
    have hrespos : 0 < 80 * a ^ 2 + 16 * w * j ^ 2 := by positivity
    have hDhi : D ≤ 80 * a ^ 2 + 16 * w * j ^ 2 :=
      Int.le_of_dvd hrespos ⟨w * j ^ 2 - L * B, hres.symm⟩
    have hwj : w * j ≤ T := by
      calc
        w * j ≤ (w * j) * h := by
          simpa only [mul_one] using
            mul_le_mul_of_nonneg_left (show 1 ≤ h by omega) (by positivity : 0 ≤ w * j)
        _ = T := by dsimp [T]; ring
    have hwj_sq : w * j ^ 2 ≤ T ^ 2 := by
      have hw1 : 1 ≤ w := by omega
      have h := mul_le_mul_of_nonneg_right hw1 (by positivity : 0 ≤ w * j ^ 2)
      have hs := pow_le_pow_left₀ (by positivity : 0 ≤ w * j) hwj 2
      nlinarith only [h, hs]
    have he_sq := mul_le_mul_of_nonneg_right he8 he.le
    have ha_sq_e := mul_le_mul_of_nonneg_left he1 (by positivity : 0 ≤ 336 * a ^ 2)
    have hbound : 80 * a ^ 2 + 16 * (4 * a + e) ^ 2 ≤ (336 * a ^ 2 + 256 * a) * e := by
      nlinarith only [he_sq, ha_sq_e]
    have hcoef : 336 * a ^ 2 + 256 * a < 1000 * a ^ 2 := by
      linarith only [ha_sq, ha]
    have hclose : D < 5 * e * Q := calc
      D ≤ 80 * a ^ 2 + 16 * (4 * a + e) ^ 2 := by
        rw [hTe] at hwj_sq
        linarith only [hDhi, hwj_sq]
      _ ≤ (336 * a ^ 2 + 256 * a) * e := hbound
      _ < 1000 * a ^ 2 * e := mul_lt_mul_of_pos_right hcoef he
      _ < 5 * e * Q := by nlinarith only [mul_lt_mul_of_pos_right hQ he]
    exact (not_lt_of_ge hclose.le hDlo).elim

/-- The sharper Type I bound for natural-number witnesses, with the equation
defining `f` in additive form. -/
theorem whj_eq_four_a_of_large_Q_nat {a w h j Q r f k : ℕ}
    (ha : 0 < a) (hw : 0 < w) (hh : 0 < h) (hj : 0 < j) (hf : 0 < f)
    (hr_eq : 4 * r = h + j * Q) (hf_eq : f + 5 * a * Q = 5 * w * h * r + 4)
    (hfk : f * k = 5 * w * r ^ 2 + 1)
    (hkQ : Q ∣ 4 * k - 1) (hk5 : k % 5 = 4) (hQ5 : Q.Coprime 5)
    (hwhj : w * h * j ≤ 12 * a) (hQ : 200 * a ^ 2 < Q) :
    w * h * j = 4 * a := by
  have hf_eq' : (f : ℤ) + 5 * (a : ℤ) * Q = 5 * (w : ℤ) * h * r + 4 := by
    exact_mod_cast hf_eq
  have hkQ' : (Q : ℤ) ∣ 4 * (k : ℤ) - 1 := by
    have h := Int.natCast_dvd_natCast.mpr hkQ
    rw [Int.natCast_sub (by omega : 1 ≤ 4 * k)] at h
    exact_mod_cast h
  have hQ5' : (Q : ℤ).gcd 5 = 1 := by
    change (Q : ℤ).gcd ((5 : ℕ) : ℤ) = 1
    rw [Int.gcd_natCast_natCast]
    exact hQ5
  have h : (w : ℤ) * h * j = 4 * (a : ℤ) :=
    whj_eq_four_a_of_large_Q (r := (r : ℤ)) (f := (f : ℤ))
      (by exact_mod_cast ha) (by exact_mod_cast hw)
      (by exact_mod_cast hh) (by exact_mod_cast hj) (by exact_mod_cast hf)
      (by exact_mod_cast hr_eq) (by linarith only [hf_eq']) (by exact_mod_cast hfk)
      hkQ' (by exact_mod_cast hk5) hQ5' (by exact_mod_cast hwhj) (by exact_mod_cast hQ)
  exact_mod_cast h

#print axioms resultant_dvd
#print axioms coefficient_eq_zero_of_large_Q
#print axioms quotient_identities
#print axioms whj_eq_four_a_of_large_Q
#print axioms whj_eq_four_a_of_large_Q_nat

end SierpinskiTypeIResultant
