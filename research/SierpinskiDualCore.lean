import SierpinskiDualCoreArithmetic
import SierpinskiPrimeNormalForm

/-! The official decomposition for dual Type II witnesses. -/

namespace SierpinskiDualCore

open SierpinskiEgyptianFractionConjecture (HasSierpinskiDecomposition)

/-- The Type II denominators witness the official rational decomposition predicate. -/
theorem hasSierpinskiDecomposition {k a b c g p : ℕ}
    (hk : 0 < k) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hp : 0 < p)
    (hgap : 5 * k * a * b = p + g) (hsum : g * c = a + b) : HasSierpinskiDecomposition p := by
  obtain ⟨hx, hy, hz, heq, _⟩ := explicit_decomposition hk ha hb hc hp hgap hsum
  apply (SierpinskiPrimeNormalForm.hasSierpinskiDecomposition_iff_decomposition hp).mpr
  refine ⟨_, _, _, hx, hy, hz, ?_⟩
  simpa only [SierpinskiPrimeNormalForm.Decomposition, add_assoc, add_left_comm, add_comm]
    using heq

/-- The exact quotients give an official decomposition and an explicit product witness. -/
theorem decomposition_of_divisors {k a g p : ℕ}
    (hk : 0 < k) (ha : 0 < a) (hg : 0 < g) (hp : 0 < p)
    (hcore : g ∣ p + 5 * k * a ^ 2) (hgap : 5 * k * a ∣ p + g)
    (hcop : Nat.Coprime g (5 * k * a)) :
    let b := (p + g) / (5 * k * a)
    let c := (a + b) / g
    let X := k * a * b
    let Y := p * k * a * c
    let Z := p * k * b * c
    HasSierpinskiDecomposition p ∧
      p * X * Y * Z = (p * k) * (p * k * a * b * c) ^ 2 := by
  obtain ⟨hb, hc, hgap', hsum⟩ := parameters_of_divisors hk ha hg hp hcore hgap hcop
  obtain ⟨_, _, _, _, hproduct⟩ := explicit_decomposition hk ha hb hc hp hgap' hsum
  exact ⟨hasSierpinskiDecomposition hk ha hb hc hp hgap' hsum, hproduct⟩

#print axioms hasSierpinskiDecomposition
#print axioms decomposition_of_divisors

end SierpinskiDualCore
