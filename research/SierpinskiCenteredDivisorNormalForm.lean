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
  exact ⟨r, s, k, hr, hs, hk, hrs, ha.imp (fun h => h ▸ hnum) (fun h => h ▸ hnum)⟩

#print axioms normalForm_of_divisor

end SierpinskiCenteredDivisor
