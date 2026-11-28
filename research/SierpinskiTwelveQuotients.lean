import SierpinskiSixQuotients
import SierpinskiFourNine
import SierpinskiFourteen

/-! The six earlier tests and both normal-form alternatives at offsets four,
nine, and fourteen restrict the residual prime search. -/

namespace SierpinskiTwelveQuotients

open SierpinskiEgyptianFractionConjecture (HasSierpinskiDecomposition)
open SierpinskiPrimeNormalForm (hasSierpinskiDecomposition_iff_normalForm)
open SierpinskiSixQuotients (SixQuotientsNeutral decomposition_of_not_sixQuotientsNeutral
  universal_iff_six_quotients_neutral h2_iff_six_quotients_neutral)
open OMA.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R1 (H2)

/-- Every positive divisor of `n` is one modulo `m`. -/
def AllPositiveDivisorsOneMod (m n : ℕ) : Prop :=
  ∀ d : ℕ, 0 < d → d ∣ n → d % m = 1

/-- The six earlier quotients and the two quotients at each new offset
have only positive divisors congruent to one modulo their respective moduli. -/
def TwelveQuotientsNeutral (p : ℕ) : Prop :=
  SixQuotientsNeutral p ∧
  AllPositiveDivisorsOneMod 4 ((p + 4) / 5) ∧
  AllPositiveDivisorsOneMod 4 ((4 * p + 1) / 5) ∧
  AllPositiveDivisorsOneMod 9 ((p + 9) / 10) ∧
  AllPositiveDivisorsOneMod 9 ((9 * p + 1) / 10) ∧
  AllPositiveDivisorsOneMod 7 ((p + 14) / 15) ∧
  AllPositiveDivisorsOneMod 7 ((14 * p + 1) / 15)

/-- Failure of any quotient test gives a decomposition on the residual prime class. -/
theorem decomposition_of_not_twelveQuotientsNeutral {p : ℕ} (hp : p.Prime)
    (hpmod : p % 278460 = 1) (hn : ¬ TwelveQuotientsNeutral p) :
    HasSierpinskiDecomposition p := by
  have hp2 := hp.two_le
  have ofNormalForm := (hasSierpinskiDecomposition_iff_normalForm hp (by omega)).mpr
  by_contra hdecomp
  have neutral {a k m n : ℕ} (hk : 0 < k)
      (criterion : (∃ r s : ℕ, 0 < r ∧ 0 < s ∧ 5 * r * s ∣ a ∧ k ∣ r + s) ↔
        ∃ d : ℕ, 0 < d ∧ d ∣ n ∧ d % m ≠ 1)
      (lift : ∀ {b : ℕ}, b ∣ a → b ∣ p + k ∨ b ∣ p * k + 1) :
      AllPositiveDivisorsOneMod m n := by
    intro d hdpos hd
    by_contra hdmod
    obtain ⟨r, s, hr, hs, hprod, hsum⟩ := criterion.mpr ⟨d, hdpos, hd, hdmod⟩
    exact hdecomp (ofNormalForm ⟨r, s, k, hr, hs, hk, hsum, lift hprod⟩)
  refine hn ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · by_contra hsix
    exact hdecomp (decomposition_of_not_sixQuotientsNeutral hp hpmod hsix)
  · exact neutral (by decide) (SierpinskiFourNine.typeII_four_iff hpmod) Or.inl
  · exact neutral (by decide) (SierpinskiFourNine.typeI_four_iff hpmod)
      (fun hd => Or.inr (by simpa only [Nat.mul_comm 4 p] using hd))
  · exact neutral (by decide) (SierpinskiFourNine.typeII_nine_iff hpmod) Or.inl
  · exact neutral (by decide) (SierpinskiFourNine.typeI_nine_iff hpmod)
      (fun hd => Or.inr (by simpa only [Nat.mul_comm 9 p] using hd))
  · exact neutral (by decide) (SierpinskiFourteen.typeII_iff hpmod) Or.inl
  · exact neutral (by decide) (SierpinskiFourteen.typeI_iff hpmod)
      (fun hd => Or.inr (by simpa only [Nat.mul_comm 14 p] using hd))

private theorem decomposition_of_twelve_quotient_case {p : ℕ} (hp : p.Prime)
    (hpmod : p % 278460 = 1)
    (h : TwelveQuotientsNeutral p → HasSierpinskiDecomposition p) :
    HasSierpinskiDecomposition p := by
  by_cases hn : TwelveQuotientsNeutral p
  · exact h hn
  · exact decomposition_of_not_twelveQuotientsNeutral hp hpmod hn

/-- The official conjecture is equivalent to its restriction to primes
in the residual class with twelve neutral quotients. -/
theorem universal_iff_twelve_quotients_neutral :
    (type_of% @SierpinskiEgyptianFractionConjecture.sierpinski_egyptian_fraction_conjecture) ↔
      (∀ p : ℕ, p.Prime → p % 278460 = 1 → TwelveQuotientsNeutral p →
        HasSierpinskiDecomposition p) := by
  rw [universal_iff_six_quotients_neutral]
  constructor
  · intro h p hp hpmod hn
    exact h p hp hpmod hn.1
  · intro h p hp hpmod _
    exact decomposition_of_twelve_quotient_case hp hpmod (h p hp hpmod)

/-- Parent H2 keeps its nonprime cofactor condition. The offset-four test
implies its divisor condition. -/
theorem h2_iff_twelve_quotients_neutral :
    H2 ↔
      (∀ p : ℕ, p.Prime → p % 278460 = 1 → ¬ ((p + 4) / 5).Prime →
        TwelveQuotientsNeutral p → HasSierpinskiDecomposition p) := by
  rw [h2_iff_six_quotients_neutral]
  constructor
  · intro h p hp hpmod hcomposite hn
    apply h p hp hpmod hcomposite _ hn.1
    intro q hq
    by_cases hqpos : 0 < q
    · rw [hn.2.1 q hqpos hq]
      decide
    · have hqzero : q = 0 := by omega
      simp [hqzero]
  · intro h p hp hpmod hcomposite _ _
    exact decomposition_of_twelve_quotient_case hp hpmod (h p hp hpmod hcomposite)

#print axioms decomposition_of_not_twelveQuotientsNeutral
#print axioms universal_iff_twelve_quotients_neutral
#print axioms h2_iff_twelve_quotients_neutral

end SierpinskiTwelveQuotients
