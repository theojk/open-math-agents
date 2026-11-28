import SierpinskiPrimitiveReduction
import SierpinskiNormConic
import SierpinskiSmallNormParameter

/-! The quadratic and long-parameter cases of the residual H2 problem. -/

namespace SierpinskiResidualConic

open SierpinskiTwelveQuotients (TwelveQuotientsNeutral)
open SierpinskiCompositeSearch (CompositeWitness Offset24Neutral)
open SierpinskiResidualDivisorSearch (PivotNeutral)
open SierpinskiOffset29Residual (FurtherResidual)
open OMA.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R1 (H2)

def QuadraticFamily (p : ℕ) : Prop := ∃ x : ℤ, (p:ℤ)=5*x^2+1

/-- A bounded positive parameter, with the two norm identities and coprimality
available for a construction of the original three denominators. -/
def LongParameter (p : ℕ) : Prop :=
  let A : ℤ := ((p+4)/5 : ℕ)
  ∃ t e : ℤ, 35 ≤ t ∧ t<A ∧ (t-2).natAbs.Coprime e.natAbs ∧
    A*(4*t-3)=t^2+e^2 ∧ (4*t-3)*(p:ℤ)=5*e^2+(t-2)*(5*t-6)

theorem quadratic_or_long {p : ℕ} (hp : p.Prime) (hb : p%278460=1)
    (hn : TwelveQuotientsNeutral p) : QuadraticFamily p ∨ LongParameter p := by
  obtain ⟨x,y,u,v,_,_,hA,hB⟩ := SierpinskiPrimitiveReduction.two_primitive_norms hb hn
  let A := (p+4)/5
  have hhead : A=x^2+y^2 := by dsimp [A]; rw [hA,Nat.mul_div_cancel_left _ (by decide)]
  have hlarge : 1<A := by dsimp [A]; have := hp.two_le; omega
  obtain ⟨t,e,ht,hlt,hc,he,hh,_⟩ := SierpinskiNormConic.of_two_norms hp hlarge
    (show p+4=5*A by rw [hhead]; exact hA)
    (show 4*A=(u^2+v^2)+3 by rw [hhead]; exact hB) hhead rfl
  by_cases hs : t<35
  · left
    apply SierpinskiSmallNormParameter.quadratic_of_prime hp ht hs hb hh
    intro hd
    exact (by decide : ¬ (7:ℕ)%5=1) (hn.1.2.2 7 (by decide) hd)
  · exact Or.inr ⟨t,e,by omega,hlt,hc,he,hh⟩

/-- An exact split of H2. The first implication concerns the prime quadratic
family. Every other remaining prime supplies the long-parameter certificate. -/
theorem h2_iff_quadratic_and_long :
    H2 ↔ ∀ p : ℕ, p.Prime → p%278460=1 → ¬ ((p+4)/5).Prime →
      TwelveQuotientsNeutral p → FurtherResidual p → PivotNeutral p → Offset24Neutral p →
      (QuadraticFamily p → CompositeWitness p) ∧
      (¬ QuadraticFamily p → LongParameter p → CompositeWitness p) := by
  rw [SierpinskiCompositeSearch.h2_iff_composite_search]
  constructor
  · intro h p hp hb hc hn hf ht ho
    exact ⟨fun _ => h p hp hb hc hn hf ht ho, fun _ _ => h p hp hb hc hn hf ht ho⟩
  · intro h p hp hb hc hn hf ht ho
    obtain ⟨hs,hl⟩ := h p hp hb hc hn hf ht ho
    by_cases hq : QuadraticFamily p
    · exact hs hq
    · exact hl hq ((quadratic_or_long hp hb hn).resolve_left hq)

#print axioms quadratic_or_long
#print axioms h2_iff_quadratic_and_long

end SierpinskiResidualConic
