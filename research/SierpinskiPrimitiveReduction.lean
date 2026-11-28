import SierpinskiPrimitiveHead
import SierpinskiCompositeSearch

/-! Primitive norms for the two offset-four cofactors of a residual prime. -/

namespace SierpinskiPrimitiveReduction

open SierpinskiPrimitiveHead (PrimitiveSum primitiveSum_iff_divisors)
open SierpinskiTwelveQuotients (TwelveQuotientsNeutral)
open SierpinskiCompositeSearch (CompositeWitness Offset24Neutral)
open SierpinskiResidualDivisorSearch (PivotNeutral)
open SierpinskiOffset29Residual (FurtherResidual)
open SierpinskiEgyptianFractionConjecture (HasSierpinskiDecomposition)
open OMA.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R1 (H2)

/-- The original H2 question can be tested directly at primitive sums of squares. -/
theorem h2_iff_primitive :
    H2 ↔ ∀ p x y : ℕ, p.Prime → p % 278460 = 1 → x.Coprime y →
      p + 4 = 5 * (x^2+y^2) → ¬ (x^2+y^2).Prime → HasSierpinskiDecomposition p := by
  rw [← SierpinskiResidualPrime.restricted_h2_iff_h2]
  constructor
  · intro h p x y hp hb hc he hn
    have hdiv : (p+4)/5 = x^2+y^2 := by rw [he, Nat.mul_div_cancel_left _ (by decide)]
    have ho : (x^2+y^2) % 2 = 1 := by
      have hbase : p % 20 = 1 := by omega
      clear * - hbase he; omega
    have hlarge : 18001 < p := by have := hp.two_le; omega
    apply h p hp (by omega) hlarge (hdiv ▸ hn) _ hb
    rw [hdiv]
    exact (primitiveSum_iff_divisors ho).mp ⟨x, y, hc, rfl⟩
  · intro h p hp _ _ hn hd hb
    have ho : ((p+4)/5)%2=1 := by omega
    obtain ⟨x, y, hc, he⟩ := (primitiveSum_iff_divisors ho).mpr hd
    exact h p x y hp hb hc (by rw [← he]; omega) (he ▸ hn)

/-- In the class left by the twelve tests, both the H2 cofactor and four times
that cofactor minus three are primitive sums of squares. -/
theorem two_primitive_norms {p : ℕ} (hb : p % 278460 = 1) (hn : TwelveQuotientsNeutral p) :
    ∃ x y u v : ℕ, x.Coprime y ∧ u.Coprime v ∧ p+4=5*(x^2+y^2) ∧
      4*(x^2+y^2)=u^2+v^2+3 := by
  let A := (p+4)/5
  let B := (4*p+1)/5
  have hbase : p % 20 = 1 := by omega
  have ha : p+4=5*A := by dsimp [A]; omega
  have hb' : 4*A=B+3 := by dsimp [A,B]; omega
  have haodd : A%2=1 := by dsimp [A]; omega
  have hbodd : B%2=1 := by dsimp [B]; omega
  have get {n : ℕ} (ho : n%2=1) (hh : SierpinskiTwelveQuotients.AllPositiveDivisorsOneMod 4 n) :
      PrimitiveSum n := by
    apply (primitiveSum_iff_divisors ho).mpr
    intro d hd
    rw [hh d (Nat.pos_of_dvd_of_pos hd (by omega)) hd]
    decide
  obtain ⟨x,y,hxy,hx⟩ := get haodd hn.2.1
  obtain ⟨u,v,huv,hu⟩ := get hbodd hn.2.2.1
  exact ⟨x,y,u,v,hxy,huv,by rw [← hx]; exact ha,by rw [← hx, ← hu]; exact hb'⟩

/-- The two norm equations give a determinant-three integer matrix. Its
entries retain both primitive representations and determine p. -/
theorem determinant_three {p x y u v : ℕ} (h1 : p+4=5*(x^2+y^2))
    (h2 : 4*(x^2+y^2)=u^2+v^2+3) :
    let a : ℤ := 2*(x:ℤ)+u
    let b : ℤ := 2*(y:ℤ)+v
    let c : ℤ := (v:ℤ)-2*y
    let d : ℤ := 2*(x:ℤ)-u
    a*d-b*c=3 ∧ 16*(p:ℤ)+34=5*(a^2+b^2+c^2+d^2) := by
  dsimp only
  zify at h1 h2
  constructor
  · linear_combination h2
  · linear_combination 16*h1 + 10*h2

/-- The remaining inputs must also evade the linear and quadratic weight-two tests. -/
def WeightTwoNeutral (p : ℕ) : Prop :=
  ∀ d : ℕ, d ∣ p+10 ∨ d ∣ p^2+10 → d%5 ≠ 4

private theorem composite_iff_weight {p : ℕ} (hp : p.Prime) (hb : p%278460=1)
    (hn : TwelveQuotientsNeutral p) : CompositeWitness p ↔ (WeightTwoNeutral p → CompositeWitness p) := by
  have hgt : 5 < p := by have := hp.two_le; omega
  have h := (SierpinskiResidualDivisorSearch.decomposition_iff_boundedDivisor hp hgt).trans
    (SierpinskiCompositeSearch.boundedDivisor_iff_compositeWitness hp hb hn)
  constructor
  · exact fun hc _ => hc
  · intro h0
    by_contra hc
    apply hc
    apply h0
    intro d hd hmod
    exact hc (h.mp ((SierpinskiPrimeNormalForm.hasSierpinskiDecomposition_iff_normalForm hp hgt).mpr
      (SierpinskiWeightTwo.normalForm_of_divisor (by omega : p%10=1) hmod hd)))

theorem universal_iff_double_norm :
    (type_of% @SierpinskiEgyptianFractionConjecture.sierpinski_egyptian_fraction_conjecture) ↔
    ∀ p x y u v : ℕ, p.Prime → p%278460=1 → TwelveQuotientsNeutral p → FurtherResidual p →
      PivotNeutral p → Offset24Neutral p → x.Coprime y → u.Coprime v →
      p+4=5*(x^2+y^2) → 4*(x^2+y^2)=u^2+v^2+3 → WeightTwoNeutral p → CompositeWitness p := by
  rw [SierpinskiCompositeSearch.universal_iff_composite_search]
  constructor
  · exact fun h p _ _ _ _ hp hb hn hf ht ho _ _ _ _ _ => h p hp hb hn hf ht ho
  · intro h p hp hb hn hf ht ho
    obtain ⟨x,y,u,v,hxy,huv,hpA,hAB⟩ := two_primitive_norms hb hn
    exact (composite_iff_weight hp hb hn).mpr (h p x y u v hp hb hn hf ht ho hxy huv hpA hAB)

theorem h2_iff_double_norm :
    H2 ↔ ∀ p x y u v : ℕ, p.Prime → p%278460=1 → TwelveQuotientsNeutral p →
      ¬ (x^2+y^2).Prime → FurtherResidual p → PivotNeutral p → Offset24Neutral p →
      x.Coprime y → u.Coprime v → p+4=5*(x^2+y^2) → 4*(x^2+y^2)=u^2+v^2+3 →
      WeightTwoNeutral p → CompositeWitness p := by
  rw [SierpinskiCompositeSearch.h2_iff_composite_search]
  constructor
  · intro h p x y u v hp hb hn hc hf ht ho _ _ he _ _
    have hdiv : (p+4)/5=x^2+y^2 := by rw [he, Nat.mul_div_cancel_left _ (by decide)]
    exact h p hp hb (hdiv ▸ hc) hn hf ht ho
  · intro h p hp hb hc hn hf ht ho
    obtain ⟨x,y,u,v,hxy,huv,hpA,hAB⟩ := two_primitive_norms hb hn
    have hdiv : (p+4)/5=x^2+y^2 := by rw [hpA, Nat.mul_div_cancel_left _ (by decide)]
    exact (composite_iff_weight hp hb hn).mpr (h p x y u v hp hb hn (hdiv ▸ hc) hf ht ho hxy huv hpA hAB)

#print axioms h2_iff_primitive
#print axioms determinant_three
#print axioms universal_iff_double_norm
#print axioms h2_iff_double_norm

end SierpinskiPrimitiveReduction
