import SierpinskiCofactorFive29Exact
import SierpinskiCompositeSearch
import SierpinskiCofactorFiveProgressions

/-! Insert the exact cofactor-five test into the remaining official H2 statement. -/

namespace SierpinskiCofactorFive29Reduction

open OMA.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R1 (H2)
open SierpinskiEgyptianFractionConjecture (HasSierpinskiDecomposition)
open SierpinskiOffset29Residual (FurtherResidual)
open SierpinskiTwelveQuotients (TwelveQuotientsNeutral)
open SierpinskiResidualDivisorSearch (PivotNeutral BoundedDivisor)
open SierpinskiCompositeSearch (Offset24Neutral CompositeWitness)
open SierpinskiCofactorFive29Exact (Allowed miss_iff)

/-- When p+29=150R, every divisor of R must stay within the indicated
residues if the cofactor-five pivot fails. -/
def Neutral (p : ℕ) : Prop :=
  ∀ R : ℕ, p+29=150*R → ∀ d : ℕ, d ∣ R → Allowed (R%29) (d%29)

theorem decompose {p : ℕ} (hp : p.Prime) (h29 : p≠29) (hn : ¬ Neutral p) :
    HasSierpinskiDecomposition p := by
  by_contra hno
  apply hn
  intro R he
  apply (miss_iff hp h29 he).mp
  rintro ⟨y,z,hy,hz,hs⟩
  apply hno
  apply (SierpinskiPrimeNormalForm.hasSierpinskiDecomposition_iff_decomposition hp.pos).mpr
  exact ⟨30*R,y,z,by omega,hy,hz,by
    simpa only [SierpinskiPrimeNormalForm.Decomposition,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hs⟩

theorem h2_iff :
    H2 ↔ ∀ p : ℕ, p.Prime → p%278460=1 → ¬ ((p+4)/5).Prime →
      TwelveQuotientsNeutral p → FurtherResidual p → PivotNeutral p → Offset24Neutral p →
      Neutral p → CompositeWitness p := by
  rw [SierpinskiCompositeSearch.h2_iff_composite_search]
  constructor
  · exact fun hall p hp hb ha ht hf hpi ho _ => hall p hp hb ha ht hf hpi ho
  · intro hall p hp hb ha ht hf hpi ho
    by_cases hn : Neutral p
    · exact hall p hp hb ha ht hf hpi ho hn
    · have hp2 := hp.two_le
      have hd := decompose hp (by omega) hn
      exact (SierpinskiCompositeSearch.boundedDivisor_iff_compositeWitness hp hb ht).mp
        ((SierpinskiResidualDivisorSearch.decomposition_iff_boundedDivisor hp (by omega)).mp hd)


/-- In the cofactor-five subcase a counterexample must lie in one of
fifteen progressions for the quotient. -/
def Residual15 (p : ℕ) : Prop :=
  25 ∣ p+4 → p%20884500=3341521 ∧
    p/20884500%1247 ∈ SierpinskiCofactorFiveProgressions.exceptions

theorem decompose_of_outside {p : ℕ} (hp : p.Prime) (hb : p%278460=1)
    (hn : ¬ Residual15 p) : HasSierpinskiDecomposition p := by
  have hlarge := hp.two_le
  apply (SierpinskiPrimeNormalForm.hasSierpinskiDecomposition_iff_normalForm hp (by omega)).mpr
  by_contra hno
  apply hn
  intro h25
  have he : p%20884500=3341521 := by
    by_contra h
    exact hno (SierpinskiFiveCofactor.normalForm_of_dvd25_add_four hb h25 h)
  refine ⟨he, ?_⟩
  by_contra h
  have eqn := Nat.mod_add_div p 20884500
  rw [he] at eqn
  apply hno
  have hp' : Nat.Prime (3341521 + 20884500*(p/20884500)) := by rwa [eqn]
  have hf := SierpinskiCofactorFiveProgressions.normalForm_of_outside (p/20884500) hp' h
  rwa [eqn] at hf

theorem h2_iff_fifteen :
    H2 ↔ ∀ p : ℕ, p.Prime → p%278460=1 → ¬ ((p+4)/5).Prime →
      TwelveQuotientsNeutral p → FurtherResidual p → PivotNeutral p → Offset24Neutral p →
      Neutral p → Residual15 p → CompositeWitness p := by
  rw [h2_iff]
  constructor
  · exact fun hall p hp hb ha ht hf hpi ho h29 _ => hall p hp hb ha ht hf hpi ho h29
  · intro hall p hp hb ha ht hf hpi ho h29
    by_cases hn : Residual15 p
    · exact hall p hp hb ha ht hf hpi ho h29 hn
    · have hp2 := hp.two_le
      have hd := decompose_of_outside hp hb hn
      exact (SierpinskiCompositeSearch.boundedDivisor_iff_compositeWitness hp hb ht).mp
        ((SierpinskiResidualDivisorSearch.decomposition_iff_boundedDivisor hp (by omega)).mp hd)

#print axioms h2_iff_fifteen
#print axioms decompose
#print axioms h2_iff

end SierpinskiCofactorFive29Reduction
