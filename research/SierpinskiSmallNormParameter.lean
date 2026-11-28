import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Small parameters in the residual conic equation. The last condition in
`SixQuotientsNeutral` rules out the parameter eight by testing the divisor seven. -/

namespace SierpinskiSmallNormParameter

/-- The progression for `p` makes the shifted coordinates lie on a unit circle
modulo 55692. -/
theorem norm_mod55692 {p : ℕ} {t e : ℤ} (hp : p % 278460 = 1)
    (h : (4 * t - 3) * (p : ℤ) = 5 * e ^ 2 + (t - 2) * (5 * t - 6)) :
    (e ^ 2 + (t - 2) ^ 2) % 55692 = 1 := by
  have hp' : (p : ℤ) = 278460 * ((p : ℤ) / 278460) + 1 := by omega
  have hnorm : 5 * (e ^ 2 + (t - 2) ^ 2) = (4 * t - 3) * ((p : ℤ) - 1) + 5 := by
    linear_combination -h
  rw [hp'] at hnorm
  have he : e ^ 2 + (t - 2) ^ 2 =
      55692 * ((4 * t - 3) * ((p : ℤ) / 278460)) + 1 := by
    have hscaled : 5 * (e ^ 2 + (t - 2) ^ 2) =
        5 * (55692 * ((4 * t - 3) * ((p : ℤ) / 278460)) + 1) := by
      linear_combination hnorm
    omega
  rw [he]
  omega

private theorem shifted_residue {t e : ℤ} {m : ℕ} (hm : 1 < m)
    (hd : (m : ℤ) ∣ 55692) (h : (e ^ 2 + (t - 2) ^ 2) % 55692 = 1)
    {allowed : List ℤ}
    (check : ∀ a b : Fin m, ((a : ℤ) ^ 2 + (b : ℤ) ^ 2) % (m : ℤ) = 1 →
      (b : ℤ) ∈ allowed) :
    (t - 2) % (m : ℤ) ∈ allowed := by
  have hm' : (1 : ℤ) < m := by exact_mod_cast hm
  have residue (x : ℤ) : ∃ r : Fin m, (r : ℤ) = x % (m : ℤ) := by
    have hx₀ := Int.emod_nonneg x (by omega : (m : ℤ) ≠ 0)
    have hx₁ := Int.emod_lt_of_pos x (by omega : (0 : ℤ) < m)
    exact ⟨⟨(x % (m : ℤ)).toNat, by omega⟩, Int.toNat_of_nonneg hx₀⟩
  obtain ⟨a, ha⟩ := residue e
  obtain ⟨b, hb⟩ := residue (t - 2)
  rw [← hb]
  apply check a b
  have hnorm : e ^ 2 + (t - 2) ^ 2 ≡ 1 [ZMOD 55692] := h
  have hab := ((Int.mod_modEq e (m : ℤ)).pow 2).add
    ((Int.mod_modEq (t - 2) (m : ℤ)).pow 2)
  rw [ha, hb, (hab.trans (hnorm.of_dvd hd)).eq, Int.emod_eq_of_lt (by decide) hm']

private theorem candidates_lt_35 {t e : ℤ} (ht : 0 < t) (hlt : t < 35)
    (h : (e ^ 2 + (t - 2) ^ 2) % 55692 = 1) :
    t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 8 ∨ t = 30 := by
  have h7 : (t - 2) % 7 ∈ ([0, 1, 2, 5, 6] : List ℤ) :=
    shifted_residue (by decide) (by decide) h (by decide)
  have h9 : (t - 2) % 9 ∈ ([0, 1, 3, 6, 8] : List ℤ) :=
    shifted_residue (by decide) (by decide) h (by decide)
  have h13 : (t - 2) % 13 ∈ ([0, 1, 2, 6, 7, 11, 12] : List ℤ) :=
    shifted_residue (by decide) (by decide) h (by decide)
  have h17 : (t - 2) % 17 ∈ ([0, 1, 3, 4, 6, 11, 13, 14, 16] : List ℤ) :=
    shifted_residue (by decide) (by decide) h (by decide)
  interval_cases t <;> norm_num at *

/-- The four small moduli leave only four values below 30. -/
theorem small_parameters {t e : ℤ} (ht : 0 < t) (hlt : t < 30)
    (h : (e ^ 2 + (t - 2) ^ 2) % 55692 = 1) :
    t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 8 := by
  rcases candidates_lt_35 ht (by omega) h with rfl | rfl | rfl | rfl | rfl <;> omega

private theorem dvd_of_dvd_square {q : ℕ} (hq : q.Prime) {e : ℤ}
    (h : (q : ℤ) ∣ e ^ 2) : (q : ℤ) ∣ e := by
  rw [← Int.natAbs_dvd_natAbs] at h ⊢
  simpa only [Int.natAbs_natCast] using hq.dvd_of_dvd_pow
    (by simpa only [Int.natAbs_natCast, Int.natAbs_pow] using h : q ∣ e.natAbs ^ 2)

/-- At parameter three the integer quotient `e / 3` is the quadratic witness. -/
theorem parameter_three {p : ℕ} {e : ℤ}
    (h : 9 * (p : ℤ) = 5 * e ^ 2 + 9) :
    (3 : ℤ) ∣ e ∧ (p : ℤ) = 5 * (e / 3) ^ 2 + 1 := by
  have he3 : (3 : ℤ) ∣ e ^ 2 := by omega
  have hd := dvd_of_dvd_square (q := 3) (by decide) he3
  refine ⟨hd, ?_⟩
  obtain ⟨x, hx⟩ := hd
  have hx' : e / 3 = x := by omega
  rw [hx']
  rw [hx] at h
  have hscaled : 9 * (p : ℤ) = 9 * (5 * x ^ 2 + 1) := by
    linear_combination h
  omega

/-- At parameter eight the conic forces seven to divide the sixth quotient. -/
theorem seven_dvd_quotient_of_parameter_eight {p : ℕ} {e : ℤ}
    (hp7 : p % 7 = 1) (hp3 : p % 3 = 1)
    (h : 29 * (p : ℤ) = 5 * e ^ 2 + 204) : 7 ∣ (p + 20) / 21 := by
  have he7 : (7 : ℤ) ∣ e ^ 2 := by omega
  obtain ⟨x, hx⟩ := dvd_of_dvd_square (q := 7) (by decide) he7
  have hshift : 29 * ((p : ℤ) + 20) = 49 * (5 * x ^ 2 + 16) := by
    calc
      _ = 5 * e ^ 2 + 784 := by omega
      _ = _ := by rw [hx]; ring
  have hmul : 49 ∣ 29 * (p + 20) := by
    exact_mod_cast (show (49 : ℤ) ∣ 29 * ((p : ℤ) + 20) from ⟨_, hshift⟩)
  have h49 : 49 ∣ p + 20 :=
    (show Nat.Coprime 49 29 by decide).dvd_of_dvd_mul_left hmul
  have h3 : 3 ∣ p + 20 := by omega
  have h147 : 147 ∣ p + 20 :=
    (show Nat.Coprime 3 49 by decide).mul_dvd_of_dvd_of_dvd h3 h49
  obtain ⟨k, hk⟩ := h147
  exact ⟨k, by omega⟩

private theorem parameter_thirty_impossible {p : ℕ} {e : ℤ} (hp9 : p % 9 = 1)
    (h : 117 * (p : ℤ) = 5 * e ^ 2 + 4032) : False := by
  have he3 : (3 : ℤ) ∣ e ^ 2 := by omega
  obtain ⟨x, hx⟩ := dvd_of_dvd_square (q := 3) (by decide) he3
  rw [hx] at h
  have hscaled : 9 * (13 * (p : ℤ)) = 9 * (5 * x ^ 2 + 448) := by
    linear_combination h
  have hx9 : x ^ 2 % 9 = 3 := by omega
  have hx3 : (3 : ℤ) ∣ x ^ 2 := by omega
  obtain ⟨y, hy⟩ := dvd_of_dvd_square (q := 3) (by decide) hx3
  have hx9dvd : (9 : ℤ) ∣ x ^ 2 := ⟨y ^ 2, by rw [hy]; ring⟩
  omega

/-- Below 35 the conic gives the quadratic family, or the square at parameter two. -/
theorem small_parameter_classification {p : ℕ} {t e : ℤ}
    (ht : 0 < t) (hlt : t < 35) (hp : p % 278460 = 1)
    (h : (4 * t - 3) * (p : ℤ) = 5 * e ^ 2 + (t - 2) * (5 * t - 6))
    (hneutral : ¬ 7 ∣ (p + 20) / 21) :
    (∃ x : ℤ, (p : ℤ) = 5 * x ^ 2 + 1) ∨ (t = 2 ∧ (p : ℤ) = e ^ 2) := by
  rcases candidates_lt_35 ht hlt (norm_mod55692 hp h) with rfl | rfl | rfl | rfl | rfl
  · exact Or.inl ⟨e, by norm_num at h; exact h⟩
  · exact Or.inr ⟨rfl, by norm_num at h; omega⟩
  · have h3 : 9 * (p : ℤ) = 5 * e ^ 2 + 9 := by norm_num at h; exact h
    exact Or.inl ⟨e / 3, (parameter_three (p := p) h3).2⟩
  · exact False.elim (hneutral (seven_dvd_quotient_of_parameter_eight
      (by omega) (by omega) (by norm_num at h; exact h)))
  · exact (parameter_thirty_impossible (p := p) (by omega) (by norm_num at h; exact h)).elim

/-- A prime in the small-parameter range belongs to the quadratic family. -/
theorem quadratic_of_prime {p : ℕ} {t e : ℤ} (hprime : p.Prime)
    (ht : 0 < t) (hlt : t < 35) (hp : p % 278460 = 1)
    (h : (4 * t - 3) * (p : ℤ) = 5 * e ^ 2 + (t - 2) * (5 * t - 6))
    (hneutral : ¬ 7 ∣ (p + 20) / 21) :
    ∃ x : ℤ, (p : ℤ) = 5 * x ^ 2 + 1 := by
  rcases small_parameter_classification ht hlt hp h hneutral with hquad | ⟨_, hsquare⟩
  · exact hquad
  · have hp' := congrArg Int.natAbs hsquare
    rw [Int.natAbs_natCast, Int.natAbs_pow] at hp'
    exact ((Nat.Prime.not_prime_pow (by decide : 2 ≤ 2)) (hp' ▸ hprime)).elim

#print axioms norm_mod55692
#print axioms small_parameters
#print axioms parameter_three
#print axioms seven_dvd_quotient_of_parameter_eight
#print axioms small_parameter_classification
#print axioms quadratic_of_prime

end SierpinskiSmallNormParameter
