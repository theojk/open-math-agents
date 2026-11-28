import SierpinskiFourQuotients
import SierpinskiVariableOffset

/-! Two fixed-`r` Type II tests further restrict the residual prime search. -/

namespace SierpinskiSixQuotients

open SierpinskiEgyptianFractionConjecture (HasSierpinskiDecomposition)
open SierpinskiFourQuotients (AllPositiveDivisorsOneModFive FourQuotientsNeutral
  decomposition_of_not_fourQuotientsNeutral)
open SierpinskiPrimeNormalForm (hasSierpinskiDecomposition_iff_normalForm)
open OMA.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R1 (H2)

/-- The four earlier tests and the two fixed-`r` Type II quotients all have
only positive divisors congruent to one modulo five. -/
def SixQuotientsNeutral (p : ℕ) : Prop :=
  FourQuotientsNeutral p ∧
  AllPositiveDivisorsOneModFive ((p + 5) / 6) ∧
  AllPositiveDivisorsOneModFive ((p + 20) / 21)

/-- A residual prime has a decomposition if any of the six quotient tests fails. -/
theorem decomposition_of_not_sixQuotientsNeutral {p : ℕ} (hp : p.Prime)
    (hpmod : p % 278460 = 1) (hn : ¬ SixQuotientsNeutral p) :
    HasSierpinskiDecomposition p := by
  have hp2 := hp.two_le
  have ofTypeII {r s k h : ℕ} (hr : 0 < r) (hs : 0 < s) (hk : 0 < k)
      (hsum : r + s = k * h) (hprod : 5 * r * s = p + k) :
      HasSierpinskiDecomposition p :=
    (hasSierpinskiDecomposition_iff_normalForm hp (by omega)).mpr
      ⟨r, s, k, hr, hs, hk, ⟨h, hsum⟩, Or.inl (hprod ▸ dvd_refl _)⟩
  by_contra hdecomp
  apply hn
  refine ⟨?_, ?_, ?_⟩
  · by_contra hfour
    exact hdecomp (decomposition_of_not_fourQuotientsNeutral hp hpmod hfour)
  · intro d _ hd
    by_contra hdmod
    obtain ⟨s, k, h, hs, hk, _, hsum, hprod⟩ :=
      SierpinskiVariableOffset.typeII_r1_of_mod278460 hpmod hd hdmod
    exact hdecomp (ofTypeII (r := 1) (by decide) hs hk hsum (by simpa using hprod))
  · intro d _ hd
    by_contra hdmod
    obtain ⟨s, k, h, hs, hk, _, hsum, hprod⟩ :=
      SierpinskiVariableOffset.typeII_r2_of_mod278460 hpmod hd hdmod
    exact hdecomp (ofTypeII (r := 2) (by decide) hs hk hsum hprod)

/-- The full conjecture reduces to residual primes with six neutral quotients. -/
theorem universal_iff_six_quotients_neutral :
    (type_of% @SierpinskiEgyptianFractionConjecture.sierpinski_egyptian_fraction_conjecture) ↔
      (∀ p : ℕ, p.Prime → p % 278460 = 1 → SixQuotientsNeutral p →
        HasSierpinskiDecomposition p) := by
  rw [SierpinskiFourQuotients.universal_iff_four_quotients_neutral]
  constructor
  · intro h p hp hpmod hn
    exact h p hp hpmod hn.1
  · intro h p hp hpmod _
    by_cases hn : SixQuotientsNeutral p
    · exact h p hp hpmod hn
    · exact decomposition_of_not_sixQuotientsNeutral hp hpmod hn

/-- The parent H2 reduces to the six tests within its cofactor family. -/
theorem h2_iff_six_quotients_neutral :
    H2 ↔
      (∀ p : ℕ, p.Prime → p % 278460 = 1 → ¬ ((p + 4) / 5).Prime →
        (∀ q : ℕ, q ∣ (p + 4) / 5 → q % 4 ≠ 3) → SixQuotientsNeutral p →
        HasSierpinskiDecomposition p) := by
  rw [SierpinskiFourQuotients.h2_iff_four_quotients_neutral]
  constructor
  · intro h p hp hpmod hcomposite hdivisors hn
    exact h p hp hpmod hcomposite hdivisors hn.1
  · intro h p hp hpmod hcomposite hdivisors _
    by_cases hn : SixQuotientsNeutral p
    · exact h p hp hpmod hcomposite hdivisors hn
    · exact decomposition_of_not_sixQuotientsNeutral hp hpmod hn

#print axioms decomposition_of_not_sixQuotientsNeutral
#print axioms universal_iff_six_quotients_neutral
#print axioms h2_iff_six_quotients_neutral

end SierpinskiSixQuotients
