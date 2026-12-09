import SierpinskiPrimeNormalForm

/-! For `u + 1 = 14634375 * w`, the gap `5 * u + 4` gives three explicit
positive denominators for `5 / (10 * u ^ 6 + 10 * u ^ 3 + 1)`. -/

namespace SierpinskiCyclotomicFamily

open SierpinskiEgyptianFractionConjecture (HasSierpinskiDecomposition)

private theorem cleared_equation {p k M w r s H : ℕ}
    (hgap : 5 * M = p + k) (hsum : r + s = k * H) (hprod : M = w * r * s) :
    let y := p * w * r * H
    let z := p * w * s * H
    5 * M * y * z = p * (y * z + M * z + M * y) := by
  intro y z
  have hyz : y * z = p * w * H * (p * M * H) := by
    dsimp only [y, z]
    rw [hprod]
    ring
  have htail : M * z + M * y = p * w * H * (M * (r + s)) := by
    dsimp only [y, z]
    ring
  calc
    5 * M * y * z = (p + k) * (y * z) := by rw [hgap, Nat.mul_assoc]
    _ = p * (y * z + M * z + M * y) := by
      rw [Nat.add_assoc, hyz, htail, hsum]
      ring

/-- The cyclotomic progression has three explicit positive denominators. -/
theorem explicit_decomposition (t w : ℕ) (htw : t + 2 = 14634375 * w) :
    let u := t + 1
    let p := 10 * u ^ 6 + 10 * u ^ 3 + 1
    let B := 2 * u ^ 3 * (t ^ 2 + t + 1) + 1
    let r : ℕ := 4683
    let s := 3125 * B
    let M := (t + 2) * B
    let H := 1250 * t ^ 4 + 2750 * t ^ 3 + 3800 * t ^ 2 + 1910 * t + 1562
    let x := M
    let y := p * w * r * H
    let z := p * w * s * H
    0 < x ∧ 0 < y ∧ 0 < z ∧ 5 * x * y * z = p * (y * z + x * z + x * y) := by
  intro u p B r s M H x y z
  let k := 5 * t + 9
  have hw : 0 < w := by omega
  have hp : 0 < p := by dsimp only [p]; positivity
  have hB : 0 < B := by dsimp only [B]; positivity
  have hr : 0 < r := by decide
  have hs : 0 < s := by dsimp only [s]; positivity
  have hM : 0 < M := by dsimp only [M]; positivity
  have hH : 0 < H := by dsimp only [H]; positivity
  have hgap : 5 * M = p + k := by
    dsimp only [M, B, p, k, u]
    ring
  have hsum : r + s = k * H := by
    dsimp only [r, s, B, u, k, H]
    ring
  have hprod : M = w * r * s := by
    dsimp only [M, r, s]
    rw [htw]
    ring
  exact ⟨hM, by dsimp only [y]; positivity, by dsimp only [z]; positivity,
    cleared_equation hgap hsum hprod⟩

/-- Every parameter in the progression gives an instance of the official decomposition. -/
theorem hasSierpinskiDecomposition (t w : ℕ) (htw : t + 2 = 14634375 * w) :
    HasSierpinskiDecomposition (10 * (t + 1) ^ 6 + 10 * (t + 1) ^ 3 + 1) := by
  have hp : 0 < 10 * (t + 1) ^ 6 + 10 * (t + 1) ^ 3 + 1 := by positivity
  obtain ⟨hx, hy, hz, heq⟩ := explicit_decomposition t w htw
  exact (SierpinskiPrimeNormalForm.hasSierpinskiDecomposition_iff_decomposition hp).mpr
    ⟨_, _, _, hx, hy, hz, heq⟩

#print axioms explicit_decomposition
#print axioms hasSierpinskiDecomposition

end SierpinskiCyclotomicFamily
