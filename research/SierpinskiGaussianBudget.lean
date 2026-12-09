import SierpinskiPrimeNormalForm

/-! The factors `C + 10 * (a + 1)^2` and `C + 10 * a^2` give a budget
`p^2 + 10 * C` at `p = 10 * a * (a + 1) + C`. A divisor `q` of the first
factor redistributes the budget between the two denominators. -/

namespace SierpinskiGaussianBudget

open SierpinskiEgyptianFractionConjecture (HasSierpinskiDecomposition)
open SierpinskiPrimeNormalForm (Decomposition hasSierpinskiDecomposition_iff_decomposition)

/-- Moving a divisor from the first factor to the second preserves the budget. -/
theorem factor_budget {a C q : ℕ} (hq : q ∣ C + 10 * (a + 1) ^ 2) :
    ((C + 10 * (a + 1) ^ 2) / q) * ((C + 10 * a ^ 2) * q) =
      (10 * a * (a + 1) + C) ^ 2 + 10 * C := by
  calc
    _ = (((C + 10 * (a + 1) ^ 2) / q) * q) * (C + 10 * a ^ 2) := by ring
    _ = (C + 10 * (a + 1) ^ 2) * (C + 10 * a ^ 2) := by rw [Nat.div_mul_cancel hq]
    _ = _ := by ring

/-- For odd `p` and `C`, the budget is congruent to three modulo four. -/
theorem budget_not_square {p C : ℕ} (hp : Odd p) (hC : Odd C) : ¬ IsSquare (p ^ 2 + 10 * C) := by
  have hmod : (p ^ 2 + 10 * C) % 4 = 3 := by
    obtain ⟨u, hu⟩ := hp.exists_bit1
    obtain ⟨v, hv⟩ := hC.exists_bit1
    rw [hu, hv, show (2 * u + 1) ^ 2 + 10 * (2 * v + 1) = 4 * (u ^ 2 + u + 5 * v + 2) + 3 by ring]
    omega
  rintro ⟨r, hr⟩
  rw [hr, Nat.mul_mod] at hmod
  have hrmod := Nat.mod_lt r (by decide : 0 < 4)
  interval_cases r % 4 <;> contradiction

/-- An exact budget gives the third denominator `p * X * Y / (2 * C)`. -/
theorem explicit_decomposition {p C g h X Y : ℕ} (hp : 0 < p)
    (hbudget : g * h = p ^ 2 + 10 * C) (hX : 5 * X = p + g) (hY : 5 * Y = p + h)
    (hdiv : 2 * C ∣ p * X * Y) :
    let Z := p * X * Y / (2 * C)
    0 < X ∧ 0 < Y ∧ 0 < Z ∧ Decomposition p X Y Z := by
  intro Z
  have hXpos : 0 < X := by omega
  have hYpos : 0 < Y := by omega
  have hZ : 2 * C * Z = p * X * Y := Nat.mul_div_cancel' hdiv
  have hZpos : 0 < Z := Nat.pos_of_ne_zero (by
    intro hzero
    rw [hzero, mul_zero] at hZ
    exact (Nat.ne_of_gt (by positivity : 0 < p * X * Y)) hZ.symm)
  have hcleared : 5 * X * Y = p * (X + Y) + 2 * C := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 5)
    calc
      _ = (5 * X) * (5 * Y) := by ring
      _ = p * ((p + g) + (p + h)) + 10 * C := by
        rw [hX, hY]
        calc
          _ = p * (p + g + h) + g * h := by ring
          _ = _ := by rw [hbudget]; ring
      _ = _ := by rw [← hX, ← hY]; ring
  refine ⟨hXpos, hYpos, hZpos, ?_⟩
  unfold Decomposition
  calc
    _ = (p * (X + Y) + 2 * C) * Z := by rw [hcleared]
    _ = p * (X + Y) * Z + p * X * Y := by rw [add_mul, hZ]
    _ = _ := by ring

/-- The budget and divisibility give the official rational decomposition. -/
theorem hasSierpinskiDecomposition_of_budget {p C g h X Y : ℕ} (hp : 0 < p)
    (hbudget : g * h = p ^ 2 + 10 * C) (hX : 5 * X = p + g) (hY : 5 * Y = p + h)
    (hdiv : 2 * C ∣ p * X * Y) : HasSierpinskiDecomposition p := by
  obtain ⟨hXpos, hYpos, hZpos, heq⟩ := explicit_decomposition hp hbudget hX hY hdiv
  exact (hasSierpinskiDecomposition_iff_decomposition hp).mpr
    ⟨X, Y, _, hXpos, hYpos, hZpos, heq⟩

/-- The square supplies the `C` part of the divisibility, and `X` supplies the factor `2`. -/
theorem two_mul_dvd_of_square_dvd {a C p q X Y : ℕ} (hC : Odd C) (hq : Odd q)
    (hcop : C.Coprime (5 * q)) (hsquare : C ∣ (a * (q + 1) + 1) ^ 2)
    (hX : 5 * q * X = 10 * (a + 1) * (a * (q + 1) + 1) + C * (q + 1))
    (hY : 5 * Y = 10 * a * (a * (q + 1) + 1) + C * (q + 1)) :
    2 * C ∣ p * X * Y := by
  let t := a * (q + 1) + 1
  have hterm : C ∣ C * (q + 1) := dvd_mul_right _ _
  have hmain : C ∣ (10 * (a + 1) * t) * (10 * a * t) := by
    rw [show (10 * (a + 1) * t) * (10 * a * t) = (100 * (a + 1) * a) * t ^ 2 by ring]
    exact dvd_mul_of_dvd_right hsquare _
  have hscaled : C ∣ (5 * q * X) * (5 * Y) := by
    rw [hX, hY, add_mul, mul_add]
    exact dvd_add (dvd_add hmain (dvd_mul_of_dvd_right hterm _)) (dvd_mul_of_dvd_left hterm _)
  have hcop5 : C.Coprime 5 := hcop.coprime_dvd_right (dvd_mul_right 5 q)
  have hXY : C ∣ X * Y := (hcop.mul_right hcop5).dvd_of_dvd_mul_left (by
    rw [show (5 * q * 5) * (X * Y) = (5 * q * X) * (5 * Y) by ring]
    exact hscaled)
  have hq1 : 2 ∣ q + 1 := even_iff_two_dvd.mp hq.add_one
  have hXtwo : 2 ∣ X :=
    ((by decide : Nat.Coprime 2 5).mul_right hq.coprime_two_left).dvd_of_dvd_mul_left (by
      rw [hX]
      exact dvd_add ⟨5 * (a + 1) * t, by dsimp [t]; ring⟩ (dvd_mul_of_dvd_right hq1 C))
  have htwoC : 2 * C ∣ X * Y :=
    hC.coprime_two_left.mul_dvd_of_dvd_of_dvd (dvd_mul_of_dvd_left hXtwo Y) hXY
  simpa only [mul_assoc] using dvd_mul_of_dvd_right htwoC p

/-- An odd `C`, an eligible divisor `q`, and the square condition give a decomposition.
The congruence `5 ∣ q + 1` makes both shifted factors divisible by five. -/
theorem hasSierpinskiDecomposition {a C q : ℕ} (hC : Odd C)
    (hqA : q ∣ C + 10 * (a + 1) ^ 2) (hq5 : 5 ∣ q + 1)
    (hcop : C.Coprime (5 * q)) (hsquare : C ∣ (a * (q + 1) + 1) ^ 2) :
    HasSierpinskiDecomposition (10 * a * (a + 1) + C) := by
  let p := 10 * a * (a + 1) + C
  let g := (C + 10 * (a + 1) ^ 2) / q
  let h := (C + 10 * a ^ 2) * q
  let t := a * (q + 1) + 1
  have hqg : q * g = C + 10 * (a + 1) ^ 2 := Nat.mul_div_cancel' hqA
  have hAodd : Odd (C + 10 * (a + 1) ^ 2) :=
    hC.add_even ((by decide : Even (10 : ℕ)).mul_right _)
  have hq : Odd q := (Nat.odd_mul.mp (show Odd (q * g) by rwa [hqg])).1
  have hshiftX : q * (p + g) = 10 * (a + 1) * t + C * (q + 1) := by
    rw [mul_add, hqg]
    dsimp only [p, t]
    ring
  have hshiftY : p + h = 10 * a * t + C * (q + 1) := by
    dsimp only [p, h, t]
    ring
  have hfive (b : ℕ) : 5 ∣ 10 * b * t + C * (q + 1) :=
    dvd_add ⟨2 * b * t, by ring⟩ (dvd_mul_of_dvd_right hq5 C)
  have h5q : (5 : ℕ).Coprime q := (by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr (by omega)
  have hXdiv : 5 ∣ p + g := h5q.dvd_of_dvd_mul_left (by rw [hshiftX]; exact hfive (a + 1))
  have hYdiv : 5 ∣ p + h := by rw [hshiftY]; exact hfive a
  let X := (p + g) / 5
  let Y := (p + h) / 5
  have hX : 5 * X = p + g := Nat.mul_div_cancel' hXdiv
  have hY : 5 * Y = p + h := Nat.mul_div_cancel' hYdiv
  have hXscaled : 5 * q * X = 10 * (a + 1) * t + C * (q + 1) := by
    rw [show 5 * q * X = q * (5 * X) by ring, hX, hshiftX]
  have hYscaled : 5 * Y = 10 * a * t + C * (q + 1) := hY.trans hshiftY
  have hp : 0 < p := by
    have hCpos : 0 < C := by obtain ⟨k, hk⟩ := hC; omega
    dsimp only [p]
    positivity
  exact hasSierpinskiDecomposition_of_budget hp (factor_budget hqA) hX hY
    (two_mul_dvd_of_square_dvd hC hq hcop hsquare hXscaled hYscaled)

#print axioms factor_budget
#print axioms budget_not_square
#print axioms explicit_decomposition
#print axioms hasSierpinskiDecomposition_of_budget
#print axioms two_mul_dvd_of_square_dvd
#print axioms hasSierpinskiDecomposition

end SierpinskiGaussianBudget
