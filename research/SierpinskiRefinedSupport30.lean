import SierpinskiRefinedSupport30Light
import SierpinskiPrimeNormalForm

namespace SierpinskiRefinedSupport

open SierpinskiEgyptianFractionConjecture (HasSierpinskiDecomposition)

/-- Every prime `1 + 278460 * t` has a decomposition when `gcd t 1009470 = 30`. -/
theorem hasSierpinskiDecomposition_of_gcd_eq_30 {t : ℕ}
    (hp : (1 + 278460 * t).Prime) (hg : t.gcd 1009470 = 30) :
    HasSierpinskiDecomposition (1 + 278460 * t) :=
  (SierpinskiPrimeNormalForm.hasSierpinskiDecomposition_iff_decomposition hp.pos).mpr
    (SierpinskiPrimeNormalForm.decomposition_of_normalForm hp.pos (normalForm_of_gcd_eq_30 hp hg))

#print axioms hasSierpinskiDecomposition_of_gcd_eq_30

end SierpinskiRefinedSupport
