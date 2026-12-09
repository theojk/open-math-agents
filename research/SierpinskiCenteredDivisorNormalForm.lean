import SierpinskiCenteredDivisor
import SierpinskiPrimeNormalForm

/-! The centered square-divisor test supplies either branch of the prime normal form. -/

namespace SierpinskiCenteredDivisor

open SierpinskiPrimeNormalForm (NormalForm)

/-- Use the Type II numerator `p + k` or the Type I numerator `p * k + 1`. -/
theorem normalForm_of_divisor {p k n d : ℕ} (hn : 0 < n) (hkn : Nat.Coprime k n)
    (ha : 5 * n = p + k ∨ 5 * n = p * k + 1)
    (hd : d ∣ n ^ 2) (hsum : k ∣ d + n) : NormalForm p := by
  obtain ⟨r, s, hr, hs, hk, hrs, hnum⟩ :=
    (normalFormWitness_iff hn hkn rfl).mpr ⟨d, hd, hsum⟩
  refine ⟨r, s, k, hr, hs, hk, hrs, ?_⟩
  rcases ha with h | h
  · exact Or.inl (by rw [← h]; exact hnum)
  · exact Or.inr (by rw [← h]; exact hnum)

#print axioms normalForm_of_divisor

end SierpinskiCenteredDivisor
