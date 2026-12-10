import SierpinskiDualPaired

/-! The three bounded divisor tests characterize positive Type II parameters. -/

namespace SierpinskiDualCore

/-- At least one of the three Type II divisor tests holds at a positive index within the cubic bound. -/
def BoundedPairedHit (k p : ℕ) : Prop :=
  ∃ n : ℕ, 0 < n ∧ 5 * k * n ^ 3 ≤ 6 * p ∧
    ((∃ f h : ℕ, 0 < f ∧ 0 < h ∧ f * h = p + (5 * k * n) * n ∧ 5 * k * n ∣ f + 1) ∨
     (∃ f h : ℕ, 0 < f ∧ 0 < h ∧ f * h = (5 * k * n) * p * n + 1 ∧ 5 * k * n ∣ f + 1) ∨
     (∃ a b : ℕ, 0 < a ∧ 0 < b ∧ 5 * k * a * b = p + n ∧ n ∣ a + b))

private theorem bounded_paired_hit_of_ordered_parameters {k p a b c g : ℕ}
    (hk : 0 < k) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hg : 0 < g)
    (hab : a ≤ b) (hgap : 5 * k * a * b = p + g) (hsum : g * c = a + b) :
    BoundedPairedHit k p := by
  have ha_le_mul : a ≤ a * b := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left a (show 1 ≤ b from hb)
  have hb_le_mul : b ≤ a * b := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right b (show 1 ≤ a from ha)
  have hgle : g ≤ 2 * (a * b) := calc
    g ≤ g * c := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left g (show 1 ≤ c from hc)
    _ = a + b := hsum
    _ ≤ 2 * (a * b) := by omega
  have hfive : 5 * (a * b) ≤ 5 * k * a * b := by
    simpa only [Nat.mul_assoc] using
      Nat.mul_le_mul_right (a * b) (show 5 ≤ 5 * k by omega)
  have hprodle : 5 * k * a * b ≤ 3 * p := by omega
  refine ⟨min a (min c g), by positivity, ?_, ?_⟩
  · calc
      _ ≤ (5 * k) * (2 * a * b) :=
        Nat.mul_le_mul_left (5 * k) (min_cube_le_two_mul hab ((Nat.mul_comm c g).trans hsum))
      _ = 2 * (5 * k * a * b) := by ring
      _ ≤ 6 * p := by omega
  · have affine_ge (x : ℕ) (hx : 0 < x) : 5 ≤ 5 * k * x * c := calc
      5 = 5 * 1 * 1 * 1 := by decide
      _ ≤ 5 * k * x * c := Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left 5 hk) hx) hc
    let f := 5 * k * a * c - 1
    have hfge := affine_ge a ha
    have hfpos : 0 < f := by dsimp only [f]; omega
    have hf : f + 1 = 5 * k * a * c := by dsimp only [f]; omega
    rcases le_total a (min c g) with ham | hma
    · rw [min_eq_left ham]
      have hgfa : g * (f + 1) = p + (5 * k * a) * a + g := calc
        _ = (5 * k * a) * (g * c) := by rw [hf]; ring
        _ = (5 * k * a) * a + 5 * k * a * b := by rw [hsum, Nat.mul_add]
        _ = _ := by rw [hgap]; ac_rfl
      have hgf : g * f = p + (5 * k * a) * a := by
        rw [Nat.mul_add, Nat.mul_one] at hgfa
        omega
      exact Or.inl ⟨f, g, hfpos, hg, (Nat.mul_comm f g).trans hgf,
        by rw [hf]; exact dvd_mul_right _ _⟩
    · rw [min_eq_right hma]
      rcases le_total c g with hcg | hgc
      · rw [min_eq_left hcg]
        let h := 5 * k * b * c - 1
        have hhge := affine_ge b hb
        have hhpos : 0 < h := by dsimp only [h]; omega
        have hh : h + 1 = 5 * k * b * c := by dsimp only [h]; omega
        have hprod : (f + 1) * (h + 1) = (5 * k * c) * (p * c + (a + b)) := calc
          _ = (5 * k * c) * ((5 * k * a * b) * c) := by rw [hf, hh]; ring
          _ = _ := by rw [hgap, Nat.add_mul, hsum]
        have hfh : f * h = (5 * k * c) * p * c + 1 := by
          apply Nat.add_right_cancel (m := (f + 1) + (h + 1))
          calc
            _ = (f + 1) * (h + 1) + 1 := by ring
            _ = _ := by rw [hprod, hf, hh]; ring
        exact Or.inr (Or.inl ⟨f, h, hfpos, hhpos, hfh, ⟨a, by rw [hf]; ring⟩⟩)
      · rw [min_eq_right hgc]
        exact Or.inr (Or.inr ⟨a, b, ha, hb, hgap, ⟨c, hsum.symm⟩⟩)

/-- For positive `k` and `p`, the bounded tests hold exactly when positive Type II parameters exist. -/
theorem parameters_iff_bounded_paired_hit {k p : ℕ} (hk : 0 < k) (hp : 0 < p) :
    (∃ a b c g : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < g ∧
      5 * k * a * b = p + g ∧ g * c = a + b) ↔ BoundedPairedHit k p := by
  constructor
  · rintro ⟨a, b, c, g, ha, hb, hc, hg, hgap, hsum⟩
    rcases le_total a b with hab | hba
    · exact bounded_paired_hit_of_ordered_parameters hk ha hb hc hg hab hgap hsum
    · exact bounded_paired_hit_of_ordered_parameters hk hb ha hc hg hba
        (by simpa only [Nat.mul_assoc, Nat.mul_comm a b] using hgap)
        (hsum.trans (Nat.add_comm a b))
  · rintro ⟨n, hn, _, hit⟩
    exact parameters_of_paired_hit hk hn hp hit

#print axioms parameters_iff_bounded_paired_hit

end SierpinskiDualCore
