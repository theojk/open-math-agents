import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Tactic.Ring

/-! Two constructions of three positive denominators for `5 / (20 * u^2 + 1)`. -/

namespace SierpinskiNormNineteen

private theorem decomposition_of_product_sum {u r s h : ℕ}
    (hrs : r * s = 2 * (u ^ 2 + 1)) (hsum : r + s = 19 * h) :
    let p := 20 * u ^ 2 + 1
    let C := 4 * (u ^ 2 + 1)
    let D := 2 * p * h * r
    let E := 2 * p * h * s
    0 < C ∧ 0 < D ∧ 0 < E ∧ 5 * C * D * E = p * (D * E + C * E + C * D) := by
  dsimp only
  have hrs_pos : 0 < r * s := by omega
  have hr_pos := Nat.pos_of_mul_pos_right hrs_pos
  have hs_pos := Nat.pos_of_mul_pos_left hrs_pos
  have hh_pos : 0 < h := by omega
  let p := 20 * u ^ 2 + 1
  let C := 4 * (u ^ 2 + 1)
  let a := 2 * p * h
  change 0 < C ∧ 0 < a * r ∧ 0 < a * s ∧
    5 * C * (a * r) * (a * s) = p * ((a * r) * (a * s) + C * (a * s) + C * (a * r))
  have ha_pos : 0 < a := Nat.mul_pos (by dsimp [p]; omega) hh_pos
  refine ⟨by dsimp [C]; omega, Nat.mul_pos ha_pos hr_pos, Nat.mul_pos ha_pos hs_pos, ?_⟩
  have hhead : 5 * C = p + 19 := by dsimp [C, p]; ring
  have htail : 19 * (a * r * s) = p * C * (r + s) := by
    calc
      _ = p * (2 * (r * s)) * (19 * h) := by dsimp [a]; ring
      _ = _ := by rw [hrs, hsum]; dsimp [C]; ring
  calc
    _ = p * ((a * r) * (a * s)) + a * (19 * (a * r * s)) := by rw [hhead]; ring
    _ = _ := by rw [htail]; ring

/-- The divisor of residue six makes the complementary factor have residue thirteen. -/
theorem decomposition_of_divisor {u r : ℕ} (hu : 19 ∣ u)
    (hr : r ∣ u ^ 2 + 1) (hr₁₉ : r % 19 = 6) :
    let p := 20 * u ^ 2 + 1
    let s := 2 * (u ^ 2 + 1) / r
    let h := (r + s) / 19
    let C := 4 * (u ^ 2 + 1)
    let D := 2 * p * h * r
    let E := 2 * p * h * s
    0 < C ∧ 0 < D ∧ 0 < E ∧ 5 * C * D * E = p * (D * E + C * E + C * D) := by
  let s := 2 * (u ^ 2 + 1) / r
  have hrs : r * s = 2 * (u ^ 2 + 1) := by
    exact Nat.mul_div_cancel' (dvd_mul_of_dvd_right hr 2)
  have hu₀ := Nat.mod_eq_zero_of_dvd hu
  have hrs₁₉ := congrArg (· % 19) hrs
  rw [Nat.mul_mod r s, hr₁₉, Nat.mul_mod 2, Nat.add_mod (u ^ 2) 1, pow_two,
    Nat.mul_mod u u, hu₀] at hrs₁₉
  norm_num at hrs₁₉
  have hs₁₉ : s % 19 = 13 := by omega
  have hd : 19 ∣ r + s := by omega
  have hsum : r + s = 19 * ((r + s) / 19) := (Nat.mul_div_cancel' hd).symm
  exact decomposition_of_product_sum hrs hsum

/-- The Pell equation supplies the product, and divisibility of `V` supplies the sum. -/
theorem decomposition_of_pell {K V : ℕ} (hPell : V ^ 2 = 8 * K ^ 2 + 1)
    (hOdd : V % 2 = 1) (hV : 19 ∣ V) :
    let x := 6 * K
    let p := 5 * x ^ 2 + 1
    let r := (3 * V - 1) / 2
    let s := (3 * V + 1) / 2
    let h := (r + s) / 19
    let C := x ^ 2 + 4
    let D := 2 * p * h * r
    let E := 2 * p * h * s
    0 < C ∧ 0 < D ∧ 0 < E ∧ 5 * C * D * E = p * (D * E + C * E + C * D) := by
  let r := (3 * V - 1) / 2
  let s := (3 * V + 1) / 2
  have hr : 2 * r + 1 = 3 * V := by dsimp [r]; omega
  have hs : s = r + 1 := by dsimp [r, s]; omega
  have hsumV : r + s = 3 * V := by omega
  have hd : 19 ∣ r + s := hsumV ▸ dvd_mul_of_dvd_right hV 3
  have hsum : r + s = 19 * ((r + s) / 19) := (Nat.mul_div_cancel' hd).symm
  have hprod : 4 * (r * s) + 1 = 4 * (2 * ((3 * K) ^ 2 + 1)) + 1 := by
    calc
      _ = (2 * r + 1) ^ 2 := by rw [hs]; ring
      _ = 9 * V ^ 2 := by rw [hr]; ring
      _ = _ := by rw [hPell]; ring
  have hrs : r * s = 2 * ((3 * K) ^ 2 + 1) := by omega
  have hp : 20 * (3 * K) ^ 2 + 1 = 5 * (6 * K) ^ 2 + 1 := by ring
  have hC : 4 * ((3 * K) ^ 2 + 1) = (6 * K) ^ 2 + 4 := by ring
  simpa only [hp, hC] using decomposition_of_product_sum hrs hsum

/-- The Pell pair `K = 1189`, `V = 3363` gives these three denominators. -/
theorem decomposition_254469781 :
    let p : ℕ := 254469781
    let C : ℕ := 50893960
    let D : ℕ := 1363125401036568
    let E : ℕ := 1363395647943990
    0 < C ∧ 0 < D ∧ 0 < E ∧ 5 * C * D * E = p * (D * E + C * E + C * D) :=
  decomposition_of_pell (K := 1189) (V := 3363) (by decide) (by decide) (by decide)

private theorem exists_square_add_one_coprime (M : ℕ) (hM : 0 < M) :
    ∃ a : ℕ, (a ^ 2 + 1) % 19 = 6 ∧ M.Coprime (a ^ 2 + 1) := by
  induction M using Nat.strong_induction_on with
  | h M ih =>
    have prime19 : Nat.Prime 19 := by decide
    by_cases hd : 19 ∣ M
    · obtain ⟨m, rfl⟩ := hd
      have hm : 0 < m := by omega
      have hlt : m < 19 * m := by omega
      obtain ⟨a, ha, hc⟩ := ih m hlt hm
      have h19 : Nat.Coprime 19 (a ^ 2 + 1) :=
        prime19.coprime_iff_not_dvd.mpr (by omega)
      exact ⟨a, ha, h19.mul_left hc⟩
    · have hc := (prime19.coprime_iff_not_dvd.mpr hd).symm
      obtain ⟨a, haM, ha19⟩ := Nat.chineseRemainder hc 0 9
      have ha : (a ^ 2 + 1) % 19 = 6 := (ha19.pow 2).add_right 1
      obtain ⟨b, hb⟩ := Nat.modEq_zero_iff_dvd.mp haM
      have he : a ^ 2 + 1 = 1 + (M * b ^ 2) * M := by rw [hb]; ring
      exact ⟨a, ha, he ▸ (Nat.coprime_add_mul_right_right M 1 _).mpr
        (Nat.coprime_one_right M)⟩

/-- Every positive modulus divides some positive `u` satisfying the divisor construction. -/
theorem exists_divisor_for_multiple (M : ℕ) (hM : 0 < M) :
    ∃ u r : ℕ, 0 < u ∧ M ∣ u ∧ 19 ∣ u ∧ r ∣ u ^ 2 + 1 ∧ r % 19 = 6 := by
  obtain ⟨a, ha, hM_coprime⟩ := exists_square_add_one_coprime M hM
  let r := a ^ 2 + 1
  have hr : r % 19 = 6 := ha
  have prime19 : Nat.Prime 19 := by decide
  have h19 : Nat.Coprime 19 r := prime19.coprime_iff_not_dvd.mpr (by omega)
  obtain ⟨u, huM, hur⟩ := Nat.chineseRemainder (h19.mul_left hM_coprime) 0 a
  have hu : 19 * M ∣ u := Nat.modEq_zero_iff_dvd.mp huM
  have hdr : r ∣ u ^ 2 + 1 := Nat.modEq_zero_iff_dvd.mp <|
    (hur.pow 2).add_right 1 |>.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl r))
  have hu_pos : 0 < u := by
    by_contra! hn
    have hz : u = 0 := by omega
    have hone : r ∣ 1 := by simpa [hz] using hdr
    have := Nat.dvd_one.mp hone
    omega
  exact ⟨u, r, hu_pos, (dvd_mul_left M 19).trans hu, (dvd_mul_right 19 M).trans hu, hdr, hr⟩

#print axioms decomposition_of_divisor
#print axioms decomposition_of_pell
#print axioms decomposition_254469781
#print axioms exists_divisor_for_multiple

end SierpinskiNormNineteen
