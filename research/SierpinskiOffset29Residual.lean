import SierpinskiTwelveQuotients
import SierpinskiOffset29
import SierpinskiFiveCofactor

/-! Offset 29 and the offset-four cofactor further restrict the residual prime class. -/

namespace SierpinskiOffset29Residual

open SierpinskiEgyptianFractionConjecture (HasSierpinskiDecomposition)
open SierpinskiOffset29 (typeIQuotient decomposition_of_typeIDivisor normalForm_of_typeII430)
open SierpinskiPrimeNormalForm (hasSierpinskiDecomposition_iff_normalForm)
open SierpinskiSevenFactors (Allowed29)
open SierpinskiTwelveQuotients (TwelveQuotientsNeutral universal_iff_twelve_quotients_neutral
  h2_iff_twelve_quotients_neutral)
open OMA.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R1 (H2)

/-- The additional necessary conditions for a counterexample in the residual prime class. -/
def FurtherResidual (p : ℕ) : Prop :=
  (∀ d : ℕ, d ∣ typeIQuotient p → Allowed29 d) ∧
  (¬ 430 ∣ p + 29) ∧
  (25 ∣ p + 4 → p % 20884500 = 3341521)

/-- Failure of any of the additional conditions gives a decomposition. -/
theorem decomposition_of_not_further_residual {p : ℕ} (hp : p.Prime)
    (hpmod : p % 278460 = 1) (hn : ¬ FurtherResidual p) :
    HasSierpinskiDecomposition p := by
  have hp30 : p % 30 = 1 := by
    rw [← Nat.mod_mod_of_dvd p (by decide : 30 ∣ 278460), hpmod]
  have hp5 : 5 < p := by
    have := hp.two_le
    omega
  have ofNormalForm := (hasSierpinskiDecomposition_iff_normalForm hp hp5).mpr
  by_contra hdecomp
  refine hn ⟨?_, ?_, ?_⟩
  · intro d hd
    by_contra hout
    exact hdecomp (decomposition_of_typeIDivisor hp30 hd hout)
  · intro h430
    exact hdecomp (ofNormalForm (normalForm_of_typeII430 h430))
  · intro h25
    by_contra hresidue
    exact hdecomp (ofNormalForm
      (SierpinskiFiveCofactor.normalForm_of_dvd25_add_four hpmod h25 hresidue))

/-- A prime counterexample in the residual class satisfies the additional conditions. -/
theorem further_residual_of_not_decomposition {p : ℕ} (hp : p.Prime)
    (hpmod : p % 278460 = 1) (hdecomp : ¬ HasSierpinskiDecomposition p) :
    FurtherResidual p := by
  by_contra hn
  exact hdecomp (decomposition_of_not_further_residual hp hpmod hn)

/-- The official conjecture is equivalent to the residual prime statement with both sets of tests. -/
theorem universal_iff_further_residual :
    (type_of% @SierpinskiEgyptianFractionConjecture.sierpinski_egyptian_fraction_conjecture) ↔
      (∀ p : ℕ, p.Prime → p % 278460 = 1 → TwelveQuotientsNeutral p →
        FurtherResidual p → HasSierpinskiDecomposition p) := by
  rw [universal_iff_twelve_quotients_neutral]
  constructor
  · intro h p hp hpmod htwelve _
    exact h p hp hpmod htwelve
  · intro h p hp hpmod htwelve
    by_cases hn : FurtherResidual p
    · exact h p hp hpmod htwelve hn
    · exact decomposition_of_not_further_residual hp hpmod hn

/-- The further restriction of parent H2 keeps its nonprime cofactor condition. -/
theorem h2_iff_further_residual :
    H2 ↔
      (∀ p : ℕ, p.Prime → p % 278460 = 1 → ¬ ((p + 4) / 5).Prime →
        TwelveQuotientsNeutral p → FurtherResidual p → HasSierpinskiDecomposition p) := by
  rw [h2_iff_twelve_quotients_neutral]
  constructor
  · intro h p hp hpmod hcomposite htwelve _
    exact h p hp hpmod hcomposite htwelve
  · intro h p hp hpmod hcomposite htwelve
    by_cases hn : FurtherResidual p
    · exact h p hp hpmod hcomposite htwelve hn
    · exact decomposition_of_not_further_residual hp hpmod hn

#print axioms decomposition_of_not_further_residual
#print axioms further_residual_of_not_decomposition
#print axioms universal_iff_further_residual
#print axioms h2_iff_further_residual

end SierpinskiOffset29Residual
