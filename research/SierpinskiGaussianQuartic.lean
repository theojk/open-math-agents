import SierpinskiPrimeNormalForm

/-! Claude's quartic family with Gaussian coordinates differing by five. -/

namespace SierpinskiGaussianQuartic

open SierpinskiEgyptianFractionConjecture (HasSierpinskiDecomposition)

/-- Each natural parameter gives the three indicated positive denominators. -/
theorem explicit_decomposition (n : ℕ) :
    let u := 10687 + 237510 * n
    let p := (5 * u ^ 4 + 117) / 2
    let U := (u + 2) ^ 2 + 4
    let W := 56241 + 2500290 * n + 27788670 * n ^ 2
    let X := 1015 * U * W
    let Y := 406 * p * W
    let Z := 10 * p * U * W
    0 < X ∧ 0 < Y ∧ 0 < Z ∧ 5 * X * Y * Z = p * (Y * Z + X * Z + X * Y) := by
  intro u p U W X Y Z
  let v := 5343 + 118755 * n
  let P := 40 * v ^ 4 + 80 * v ^ 3 + 60 * v ^ 2 + 20 * v + 61
  have hnum : 5 * u ^ 4 + 117 = 2 * P := by dsimp only [u, P, v]; ring
  have hp : p = P := by dsimp only [p]; omega
  have hP : 0 < p := by rw [hp]; dsimp only [P]; positivity
  have hU : 0 < U := by dsimp only [U]; positivity
  have hW : 0 < W := by dsimp only [W]; positivity
  have hf : 10150 * U * W = 2 * p + 203 + 5 * U := by
    rw [hp]
    dsimp only [P, v, u, U, W]
    ring
  refine ⟨by dsimp only [X]; positivity, by dsimp only [Y]; positivity,
    by dsimp only [Z]; positivity, ?_⟩
  calc
    _ = (10150 * U * W) * (2030 * p ^ 2 * U * W ^ 2) := by dsimp only [X, Y, Z]; ring
    _ = (2 * p + 203 + 5 * U) * (2030 * p ^ 2 * U * W ^ 2) := by rw [hf]
    _ = _ := by dsimp only [X, Y, Z]; ring

/-- The quartic progression satisfies the official decomposition predicate. -/
theorem hasSierpinskiDecomposition (n : ℕ) :
    HasSierpinskiDecomposition ((5 * (10687 + 237510 * n) ^ 4 + 117) / 2) := by
  have hp : 0 < (5 * (10687 + 237510 * n) ^ 4 + 117) / 2 := by omega
  obtain ⟨hx, hy, hz, heq⟩ := explicit_decomposition n
  exact (SierpinskiPrimeNormalForm.hasSierpinskiDecomposition_iff_decomposition hp).mpr
    ⟨_, _, _, hx, hy, hz, heq⟩

#print axioms explicit_decomposition
#print axioms hasSierpinskiDecomposition

end SierpinskiGaussianQuartic
