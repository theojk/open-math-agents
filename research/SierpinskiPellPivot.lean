import SierpinskiVariableOffset

/-! Type II with weight one when the fixed-offset divisor target is a square. -/

namespace SierpinskiPellPivot

/-- The fixed-offset divisor criterion on the Pell equation `p + 5*r² = m²`. -/
theorem typeII_iff_squareDivisor {p r m : ℕ} (hp : 0 < p) (hr : 0 < r)
    (hsquare : p + 5 * r ^ 2 = m ^ 2) :
    (∃ s k h : ℕ, 0 < s ∧ 0 < k ∧ 0 < h ∧
      r + s = k * h ∧ 5 * r * s = p + k) ↔
    ∃ f : ℕ, f ∣ m ^ 2 ∧ 5 * r ∣ f + 1 := by
  have hfixed := SierpinskiVariableOffset.typeII_iff_fixedDivisor
    (w := 1) hp hr (by decide)
  simp only [Nat.mul_one, hsquare] at hfixed
  rw [hfixed]
  constructor
  · rintro ⟨f, _, hf, hres⟩
    exact ⟨f, hf, hres⟩
  · rintro ⟨f, hf, hres⟩
    refine ⟨f, Nat.pos_of_ne_zero ?_, hf, hres⟩
    rintro rfl
    have := Nat.le_of_dvd (by decide : 0 < 0 + 1) hres
    omega

/-- The sum equation characterizes equality of the two ratios. -/
theorem typeII_ratios_eq_iff {r s k h : ℕ} (hsum : r + s = k * h) :
    s = r ↔ k * h = 2 * r := by omega

/-- Taking the square root as the divisor gives `k = m` and `s = m*h-r`.
The final equality checks the explicit denominators for `5/p`. -/
theorem typeII_of_squareRoot {p r m h : ℕ} (hp : 0 < p) (hr : 0 < r)
    (hsquare : p + 5 * r ^ 2 = m ^ 2) (hroot : m = 5 * r * h - 1) :
    let s := m * h - r
    0 < h ∧ 0 < m ∧ 0 < s ∧ r + s = m * h ∧ 5 * r * s = p + m ∧
    3 * r ≤ s ∧ 5 * r ∣ p - 1 ∧
    let x := r * s
    let y := p * h * r
    let z := p * h * s
    0 < x ∧ 0 < y ∧ 0 < z ∧ 5 * x * y * z = p * (y * z + x * z + x * y) := by
  let s := m * h - r
  have hm : 0 < m := by
    by_contra hn
    simp [Nat.eq_zero_of_not_pos hn, Nat.ne_of_gt hp] at hsquare
  have hh : 0 < h := by
    by_contra hn
    simp [Nat.eq_zero_of_not_pos hn, Nat.ne_of_gt hm] at hroot
  have hmul : m + 1 = 5 * r * h := by omega
  have hrh : 5 * r ≤ 5 * r * h := by simpa using Nat.mul_le_mul_left (5 * r) hh
  have hmh : m ≤ m * h := by simpa using Nat.mul_le_mul_left m hh
  have hlarge : 3 * r ≤ s := by dsimp [s]; omega
  have hs : 0 < s := by omega
  have hsum : r + s = m * h := by dsimp [s]; omega
  have hsol : 5 * r * s = p + m := by
    have hbalance : 5 * r ^ 2 + 5 * r * s = m ^ 2 + m := by
      calc
        _ = (5 * r) * (r + s) := by ring1
        _ = (5 * r * h) * m := by rw [hsum]; ring1
        _ = _ := by rw [← hmul]; ring1
    rw [← hsquare] at hbalance
    omega
  have hcong : 5 * r ∣ p - 1 := by
    apply (Nat.dvd_add_iff_left (Nat.dvd_mul_right (5 * r) h)).2
    rw [show (p - 1) + (5 * r) * h = (5 * r) * s by omega]
    exact Nat.dvd_mul_right (5 * r) s
  refine ⟨hh, hm, hs, hsum, hsol, hlarge, hcong, Nat.mul_pos hr hs,
    Nat.mul_pos (Nat.mul_pos hp hh) hr, Nat.mul_pos (Nat.mul_pos hp hh) hs, ?_⟩
  calc
    _ = (p ^ 2 * h ^ 2 * r * s) * (5 * r * s) := by ring1
    _ = (p ^ 2 * h ^ 2 * r * s) * (p + m) := by rw [hsol]
    _ = (p ^ 2 * h * r * s) * (p * h + m * h) := by ring1
    _ = (p ^ 2 * h * r * s) * (p * h + (r + s)) := by rw [hsum]
    _ = _ := by ring1

/-- The two ratio bounds hold for every positive weight-one Type II witness. -/
theorem typeII_bounds {p r s k h : ℕ} (hr : 0 < r) (hs : 0 < s) (hh : 0 < h)
    (hsum : r + s = k * h) (hsol : 5 * r * s = p + k) :
    r ≤ (p + 1) / 4 ∧ (r ≤ s → (5 * r - 1) ^ 2 ≤ 5 * p + 1) := by
  have hk : k ≤ r + s := by rw [hsum]; simpa using Nat.mul_le_mul_left k hh
  have hr' : 5 * r - 1 + 1 = 5 * r := by omega
  have hs' : 5 * s - 1 + 1 = 5 * s := by omega
  have hbalance : (5 * r - 1) * (5 * s - 1) + 5 * r + 5 * s = 5 * (5 * r * s) + 1 := by
    calc
      _ = (5 * r - 1) * (5 * s - 1) + (5 * r - 1 + 1) + (5 * s - 1 + 1) := by
        rw [hr', hs']
      _ = (5 * r - 1 + 1) * (5 * s - 1 + 1) + 1 := by ring1
      _ = _ := by rw [hr', hs']; ring1
  rw [hsol] at hbalance
  have hfactor : (5 * r - 1) * (5 * s - 1) ≤ 5 * p + 1 := by omega
  constructor
  · apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).2
    have hfour := (Nat.mul_le_mul_left (5 * r - 1) (show 4 ≤ 5 * s - 1 by omega)).trans hfactor
    rw [Nat.sub_mul, Nat.one_mul] at hfour
    omega
  · intro hrs
    rw [pow_two]
    exact (Nat.mul_le_mul_left (5 * r - 1) (show 5 * r - 1 ≤ 5 * s - 1 by omega)).trans hfactor

#print axioms typeII_iff_squareDivisor
#print axioms typeII_ratios_eq_iff
#print axioms typeII_of_squareRoot
#print axioms typeII_bounds

end SierpinskiPellPivot
