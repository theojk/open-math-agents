import SierpinskiCrossModulus
import SierpinskiLargeHeadDenominators
import SierpinskiQFreeVariableDivisor

/-! The residual cofactor-five prime-pair progression after the congruence covers. -/

namespace SierpinskiCofactorFiveResidual

open SierpinskiCofactorFiveProgressions (Remaining)
open SierpinskiCrossModulus (exceptions38 restrictions38)
open SierpinskiEgyptianFractionConjecture (HasSierpinskiDecomposition)
open SierpinskiPrimeNormalForm (Decomposition NormalForm
  hasSierpinskiDecomposition_iff_decomposition hasSierpinskiDecomposition_iff_normalForm)

/-- The variable-divisor plus construction covers `n ≡ 1761 [MOD 2123]`. -/
theorem normalForm_of_index_1761 {n : ℕ} (hn : n % 2123 = 1761) :
    NormalForm (3341521 + 20884500 * n) := by
  let j := n / 2123
  let t := 2540998 + 3063060 * j
  let c := 11549991 + 13923000 * j
  have hn' : n = 1761 + 2123 * j := by
    dsimp [j]
    omega
  have ht : (133661 + 835380 * n) + 1 = 579 * t := by
    rw [hn']
    dsimp [t]
    ring
  have hc : 11 * c = 50 * t + 1 := by
    dsimp [c, t]
    ring
  have hw := SierpinskiQFreeVariableDivisor.plus (Q := 133661 + 835380 * n)
    (a := 1) (e := 2) (d := 579) (by decide) (by decide) (by decide) ht hc
  have hp : 25 * (133661 + 835380 * n) - 4 = 3341521 + 20884500 * n := by omega
  rw [← hp]
  exact hw.normalForm

/-- The whole prime-pair progression is equivalent to finding triples whose
denominators are coprime to the head prime in the remaining congruence classes. -/
theorem progression_iff :
    (∀ n : ℕ, (3341521 + 20884500 * n).Prime → (133661 + 835380 * n).Prime →
      HasSierpinskiDecomposition (3341521 + 20884500 * n)) ↔
    (∀ n : ℕ, (3341521 + 20884500 * n).Prime → (133661 + 835380 * n).Prime →
      Remaining n → n % 544939 ∈ exceptions38 → n % 2123 ≠ 1761 →
      ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ Decomposition (3341521 + 20884500 * n) x y z ∧
        (133661 + 835380 * n).Coprime x ∧ (133661 + 835380 * n).Coprime y ∧
        (133661 + 835380 * n).Coprime z) := by
  constructor
  · intro allsol n hp hQ hn _ _
    obtain ⟨x, y, z, hx, hy, hz, he, hav⟩ :=
      SierpinskiLargeHeadDenominators.progression_iff.mp allsol n hp hQ hn.1 hn.2.1
    exact ⟨x, y, z, hx, hy, hz, he, hQ.coprime_iff_not_dvd.mpr (fun h => hav (Or.inl h)),
      hQ.coprime_iff_not_dvd.mpr (fun h => hav (Or.inr (Or.inl h))),
      hQ.coprime_iff_not_dvd.mpr (fun h => hav (Or.inr (Or.inr h)))⟩
  · intro rest n hp hQ
    have ofNormalForm := (hasSierpinskiDecomposition_iff_normalForm hp (by omega)).mpr
    by_cases hnormal : NormalForm (3341521 + 20884500 * n)
    · exact ofNormalForm hnormal
    · obtain ⟨hn, h38⟩ := restrictions38 hp hnormal
      have h2123 : n % 2123 ≠ 1761 := fun h => hnormal (normalForm_of_index_1761 h)
      obtain ⟨x, y, z, hx, hy, hz, he, _⟩ := rest n hp hQ hn h38 h2123
      exact (hasSierpinskiDecomposition_iff_decomposition hp.pos).mpr ⟨x, y, z, hx, hy, hz, he⟩

#print axioms normalForm_of_index_1761
#print axioms progression_iff

end SierpinskiCofactorFiveResidual
