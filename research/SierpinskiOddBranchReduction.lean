import SierpinskiOddThree
import SierpinskiOddIndexCover
import SierpinskiOddThreePositive
import SierpinskiOddSeven
import SierpinskiPrimeNormalForm

/-! Necessary index congruences for a prime denominator congruent to six modulo 23
with odd index in the progression `p = 1 + 278460 * t`. -/

namespace SierpinskiOddBranchReduction

open SierpinskiEgyptianFractionConjecture (HasSierpinskiDecomposition)

private theorem nonzero_mod11 {p : ℕ} (hp : p.Prime) (h23 : p % 23 = 6) :
    p % 11 ≠ 0 := by
  intro h
  have hd : 11 ∣ p := Nat.dvd_of_mod_eq_zero h
  rcases (Nat.dvd_prime hp).mp hd with h1 | heq
  · exact (by decide : (11 : ℕ) ≠ 1) h1
  · rw [← heq] at h23
    exact (by decide : (11 : ℕ) % 23 ≠ 6) h23

set_option maxHeartbeats 1600000 in
theorem decomposition_or_odd_residue {t : ℕ} (hp : (1 + 278460 * t).Prime)
    (h23 : (1 + 278460 * t) % 23 = 6) (ho : t % 2 = 1) :
    HasSierpinskiDecomposition (1 + 278460 * t) ∨
      t % 899149350 ∈ ([606203037, 857128437, 878038887] : List ℕ) := by
  have hnform : SierpinskiFiveCofactor.NormalForm (1 + 278460 * t) →
      HasSierpinskiDecomposition (1 + 278460 * t) := fun h =>
    (SierpinskiPrimeNormalForm.hasSierpinskiDecomposition_iff_decomposition hp.pos).mpr
      (SierpinskiPrimeNormalForm.decomposition_of_normalForm hp.pos h)
  have h11 := nonzero_mod11 hp h23
  rcases SierpinskiOddThree.normalForm_or_indexResidues hp h23 with hn | ⟨m, ht, hm⟩
  · exact Or.inl (hnform hn)
  · rw [ht] at ho h11 hnform ⊢
    rcases SierpinskiOddIndexCover.normalForm_or_odd_residue hm ho h11 with hn | hr
    · exact Or.inl (hnform hn)
    · exact Or.inr hr

/-- Of the 24 lifts of the three odd index classes, six remain after the explicit
positive identities are applied. -/
theorem decomposition_or_six_lifts {t : ℕ} (hp : (1 + 278460 * t).Prime)
    (h23 : (1 + 278460 * t) % 23 = 6) (ho : t % 2 = 1) :
    HasSierpinskiDecomposition (1 + 278460 * t) ∨
      t % 7193194800 ∈ ([1777188237, 2655427137, 3575486937,
        4453725837, 6252024537, 7172084337] : List ℕ) := by
  rcases decomposition_or_odd_residue hp h23 ho with hd | hr
  · exact Or.inl hd
  rcases SierpinskiOddThreePositive.normalForm_or_lifts hr with hn | hl
  · exact Or.inl ((SierpinskiPrimeNormalForm.hasSierpinskiDecomposition_iff_decomposition hp.pos).mpr
      (SierpinskiPrimeNormalForm.decomposition_of_normalForm hp.pos hn))
  · exact Or.inr hl

/-- A possible counterexample in the odd branch must satisfy both residue
conditions. Their moduli are coprime. -/
theorem remaining_of_no_decomposition {t : ℕ} (hp : (1 + 278460 * t).Prime)
    (h23 : (1 + 278460 * t) % 23 = 6) (ho : t % 2 = 1)
    (hn : ¬ HasSierpinskiDecomposition (1 + 278460 * t)) :
    t % 7193194800 ∈ ([1777188237, 2655427137, 3575486937,
        4453725837, 6252024537, 7172084337] : List ℕ) ∧ t % 7 ∈ ([0, 6] : List ℕ) := by
  have h6 := (decomposition_or_six_lifts hp h23 ho).resolve_left hn
  refine ⟨h6, ?_⟩
  have htable : ∀ a ∈ ([1777188237, 2655427137, 3575486937,
      4453725837, 6252024537, 7172084337] : List ℕ), a % 115 = 87 := by decide
  have h115 : t % 115 = 87 := by
    rw [← Nat.mod_mod_of_dvd t (by decide : 115 ∣ 7193194800)]
    exact htable _ h6
  apply (SierpinskiOddSeven.normalForm_or_index7 h115 ho).resolve_left
  intro hf
  exact hn ((SierpinskiPrimeNormalForm.hasSierpinskiDecomposition_iff_decomposition hp.pos).mpr
    (SierpinskiPrimeNormalForm.decomposition_of_normalForm hp.pos hf))

#print axioms remaining_of_no_decomposition
#print axioms decomposition_or_six_lifts
#print axioms decomposition_or_odd_residue

end SierpinskiOddBranchReduction
