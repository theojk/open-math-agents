import SierpinskiPrimeNormalForm
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Positive denominators for square heads with the factors three and seven on opposite sides
of the factorization of `p^2 + 20`. -/

namespace SierpinskiMixedSquareHead

/-- The four residues modulo 21 give a representation at the fixed scale two. -/
theorem parameters {p u : ℕ} (heq : p+4=5*u^2)
    (hu : u%21=8 ∨ u%21=10 ∨ u%21=11 ∨ u%21=13) :
    ∃ r s : ℕ, 0 < r ∧ 0 < s ∧ 10*r*s=p*(r+s)+2 := by
  rcases hu with h | h | h | h
  · obtain ⟨t, rfl⟩ : ∃ t : ℕ, u=21*t+8 := ⟨u/21, by omega⟩
    have H : 5*(21*t+8)^2=(2205*t^2+1680*t+316)+4 := by ring
    have hp : p=2205*t^2+1680*t+316 := by omega
    refine ⟨315*t^2+249*t+49, 735*t^2+511*t+89, by positivity, by positivity, ?_⟩
    rw [hp]
    ring
  · obtain ⟨t, rfl⟩ : ∃ t : ℕ, u=21*t+10 := ⟨u/21, by omega⟩
    have H : 5*(21*t+10)^2=(2205*t^2+2100*t+496)+4 := by ring
    have hp : p=2205*t^2+2100*t+496 := by omega
    refine ⟨315*t^2+291*t+67, 735*t^2+749*t+191, by positivity, by positivity, ?_⟩
    rw [hp]
    ring
  · obtain ⟨t, rfl⟩ : ∃ t : ℕ, u=21*t+11 := ⟨u/21, by omega⟩
    have H : 5*(21*t+11)^2=(2205*t^2+2310*t+601)+4 := by ring
    have hp : p=2205*t^2+2310*t+601 := by omega
    refine ⟨315*t^2+339*t+91, 735*t^2+721*t+177, by positivity, by positivity, ?_⟩
    rw [hp]
    ring
  · obtain ⟨t, rfl⟩ : ∃ t : ℕ, u=21*t+13 := ⟨u/21, by omega⟩
    have H : 5*(21*t+13)^2=(2205*t^2+2730*t+841)+4 := by ring
    have hp : p=2205*t^2+2730*t+841 := by omega
    refine ⟨315*t^2+381*t+115, 735*t^2+959*t+313, by positivity, by positivity, ?_⟩
    rw [hp]
    ring

/-- For each such square head the three positive denominators are 2r, 2s and prs. -/
theorem hasSierpinskiDecomposition {p u : ℕ} (hp : 0 < p) (heq : p+4=5*u^2)
    (hu : u%21=8 ∨ u%21=10 ∨ u%21=11 ∨ u%21=13) :
    SierpinskiEgyptianFractionConjecture.HasSierpinskiDecomposition p := by
  obtain ⟨r,s,hr,hs,h⟩ := parameters heq hu
  apply (SierpinskiPrimeNormalForm.hasSierpinskiDecomposition_iff_decomposition hp).mpr
  refine ⟨2*r, 2*s, p*r*s, by positivity, by positivity, by positivity, ?_⟩
  unfold SierpinskiPrimeNormalForm.Decomposition
  calc
    _ = (2*p*r*s)*(10*r*s) := by ring
    _ = (2*p*r*s)*(p*(r+s)+2) := by rw [h]
    _ = _ := by ring

#print axioms parameters
#print axioms hasSierpinskiDecomposition

end SierpinskiMixedSquareHead
