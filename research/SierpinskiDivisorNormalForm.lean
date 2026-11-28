import SierpinskiDivisorSwap
import Init.Data.Nat.Coprime

/-! The Type I divisor criterion for arbitrary positive `p` coprime to `h`. -/

namespace SierpinskiDivisorNormalForm

open SierpinskiDivisorSwap (TypeI)

private theorem typeI_iff_balance {p r h s w : ℕ} (hr : 0 < r) (hh : 0 < h)
    (hcop : h.Coprime p) :
    TypeI p r h s w ↔ h * (5 * w * r * s) = p * (r + s) + h := by
  constructor
  · rintro ⟨k, _, hsum, heq⟩
    rw [heq, hsum]
    ring1
  · intro hb
    have hdiv : h ∣ p * (r + s) :=
      (Nat.dvd_add_iff_left (Nat.dvd_refl h)).mpr (hb ▸ Nat.dvd_mul_right h _)
    obtain ⟨k, hsum⟩ := hcop.dvd_of_dvd_mul_left hdiv
    have hk : 0 < k := by
      by_contra! hzero
      simp [show k = 0 by omega] at hsum
      omega
    refine ⟨k, hk, hsum.trans (Nat.mul_comm h k), Nat.eq_of_mul_eq_mul_left hh ?_⟩
    rw [hb, hsum]
    ring1

/-- With fixed positive `p`, `r` and `h`, and `h` coprime to `p`, the Type I
witnesses give the divisor `5 * r * h * w - p` with complementary factor `s`. -/
theorem exists_typeI_iff_divisor {p r h : ℕ} (hp : 0 < p) (hr : 0 < r) (hh : 0 < h)
    (hcop : h.Coprime p) :
    (∃ s w : ℕ, 0 < s ∧ 0 < w ∧ TypeI p r h s w) ↔
      ∃ d : ℕ, 0 < d ∧ d ∣ p * r + h ∧ 5 * r * h ∣ d + p := by
  simp only [typeI_iff_balance hr hh hcop]
  constructor
  · rintro ⟨s, w, _, _, hb⟩
    have he : (5 * r * h * w) * s = p * s + (p * r + h) := by
      calc
        _ = h * (5 * w * r * s) := by ring1
        _ = _ := by rw [hb]; ring1
    have hlt : p < 5 * r * h * w :=
      Nat.lt_of_mul_lt_mul_right (a := s) (by omega)
    let d := 5 * r * h * w - p
    have hplus : d + p = 5 * r * h * w := by dsimp [d]; omega
    have hproduct : d * s + p * s = p * s + (p * r + h) := by
      rw [← Nat.add_mul, hplus, he]
    exact ⟨d, by dsimp [d]; omega, ⟨s, by omega⟩, ⟨w, hplus⟩⟩
  · rintro ⟨d, _, ⟨s, hs⟩, ⟨w, hw⟩⟩
    have hspos : 0 < s := Nat.pos_of_ne_zero (by
      rintro rfl
      simp at hs
      omega)
    have hwpos : 0 < w := Nat.pos_of_ne_zero (by
      rintro rfl
      exact (Nat.ne_of_gt (Nat.add_pos_left hp d)) (by simpa [Nat.add_comm] using hw))
    refine ⟨s, w, hspos, hwpos, ?_⟩
    calc
      h * (5 * w * r * s) = (5 * r * h * w) * s := by ring1
      _ = (d + p) * s := by rw [hw]
      _ = p * (r + s) + h := by rw [Nat.add_mul, ← hs]; ring1

#print axioms exists_typeI_iff_divisor

end SierpinskiDivisorNormalForm
