import SierpinskiIndexEleven
import SierpinskiPrimeNormalForm

namespace SierpinskiIndexEleven

open SierpinskiEgyptianFractionConjecture (HasSierpinskiDecomposition)

/-- A counterexample in the mod-23 branch has index divisible by 11. -/
theorem eleven_dvd_of_no_decomposition {t : ℕ} (hp : (1 + 278460 * t).Prime)
    (h23 : (1 + 278460 * t) % 23 = 6)
    (hn : ¬ HasSierpinskiDecomposition (1 + 278460 * t)) : 11 ∣ t :=
  (normalForm_or_eleven hp h23).resolve_left fun hf =>
    hn ((SierpinskiPrimeNormalForm.hasSierpinskiDecomposition_iff_decomposition hp.pos).mpr
      (SierpinskiPrimeNormalForm.decomposition_of_normalForm hp.pos hf))

#print axioms eleven_dvd_of_no_decomposition

end SierpinskiIndexEleven
