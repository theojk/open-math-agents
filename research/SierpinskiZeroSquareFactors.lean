import SierpinskiFiveCofactor

/-! Three unit fractions from a square factor of the head `(p + 4) / 5`. -/

namespace SierpinskiZeroSquareFactors

open SierpinskiFiveCofactor (NormalForm)

/-- With `s = 9 * a + 8` and `s * w = a * b + 1`, the three denominators
are `a * s * w`, `2 * p * w * a`, and `2 * p * w * s`. -/
theorem normalForm_of_square_factor {p a b : ℕ} (ha : 0 < a)
    (hp : p + 4 = 5 * a ^ 2 * b) (hs : 9 * a + 8 ∣ a * b + 1) :
    NormalForm p := by
  obtain ⟨w, hw⟩ := hs
  refine ⟨a, 9 * a + 8, 5 * a + 4, ha, by omega, by omega,
    ⟨2, by omega⟩, Or.inl ⟨w, ?_⟩⟩
  calc
    p + (5 * a + 4) = (p + 4) + 5 * a := by omega
    _ = 5 * a * (a * b + 1) := by rw [hp]; ring1
    _ = 5 * a * (9 * a + 8) * w := by rw [hw]; ring1

/-- The certified parent H2 example in the common zero class. -/
theorem sample_normalForm : NormalForm 220817162092758171538918320001 :=
  normalForm_of_square_factor (a := 61) (b := 11868699924362169929530681)
    (by decide) (by decide) (by decide)

#print axioms normalForm_of_square_factor
#print axioms sample_normalForm

end SierpinskiZeroSquareFactors
