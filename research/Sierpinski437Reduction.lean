import Sierpinski437Certificate
import SierpinskiFactorPairCover
import SierpinskiPrimeNormalForm

/-! Extend the checked d = 437 factor-pair cover modulo 99330 through the
37 and 29 lifts. The residual classes and the finite obstructions come from
`Sierpinski437Reduction.md`. -/

namespace Sierpinski437Reduction

open SierpinskiEgyptianFractionConjecture (HasSierpinskiDecomposition)
open SierpinskiFiveCofactor (NormalForm)

theorem not_prime_at_29 : ¬ (1 + 121687020 * 29).Prime :=
  Nat.not_prime_of_dvd_of_lt (show 37 ∣ 1 + 121687020 * 29 from ⟨95376313, by decide⟩)
    (by decide) (by decide)

theorem not_prime_at_37 : ¬ (1 + 121687020 * 37).Prime :=
  Nat.not_prime_of_dvd_of_lt (show 59 ∣ 1 + 121687020 * 37 from ⟨76312199, by decide⟩)
    (by decide) (by decide)

private theorem cofactor_mod_ne_zero {R q : ℕ}
    (hR : R.Prime ∨ R.Coprime 106581090) (hq : 1 < q) (hd : q ∣ 106581090)
    (hne : R ≠ q) : R % q ≠ 0 := by
  intro hzero
  have hdiv := Nat.dvd_of_mod_eq_zero hzero
  have hq1 : q ≠ 1 := by omega
  rcases hR with hprime | hcoprime
  · exact hne (((Nat.dvd_prime hprime).mp hdiv).resolve_left hq1).symm
  · have hgcd := Nat.dvd_gcd hdiv hd
    rw [hcoprime.gcd_eq_one] at hgcd
    exact hq1 (Nat.dvd_one.mp hgcd)

private theorem denominator_mod_ne_zero {R q : ℕ}
    (hp : (1 + 121687020 * R).Prime) (hq : 2 ≤ q) (hsmall : q < 121687020) :
    (1 + 121687020 * R) % q ≠ 0 := by
  have hp2 := hp.two_le
  have hR : 1 ≤ R := by omega
  intro hzero
  exact Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero hzero) hq (by omega) hp

/-- The d = 437 cover leaves only the two displayed cofactor residues. -/
theorem normalForm_or_terminal {R : ℕ} (hp : (1 + 121687020 * R).Prime)
    (hR : R.Prime ∨ R.Coprime 106581090) :
    NormalForm (1 + 121687020 * R) ∨ R % 106581090 = 24120889 ∨ R % 106581090 = 77368699 := by
  have hbase : R.Prime ∨ R.Coprime 99330 :=
    hR.imp_right (Nat.Coprime.of_dvd_right (by decide : 99330 ∣ 106581090))
  rcases SierpinskiFactorPairCover.normalForm_or_terminal_437 hp hbase with hform | hbase
  · exact Or.inl hform
  have h37 : R ≠ 37 := fun h => not_prime_at_37 (h ▸ hp)
  rcases Sierpinski437Certificate.advance37 hbase
      (cofactor_mod_ne_zero hR (by decide) (by decide) h37)
      (denominator_mod_ne_zero hp (by decide) (by decide)) with hform | hnext
  · exact Or.inl hform
  have h29 : R ≠ 29 := fun h => not_prime_at_29 (h ▸ hp)
  rcases Sierpinski437Certificate.advance29 hnext
      (cofactor_mod_ne_zero hR (by decide) (by decide) h29)
      (denominator_mod_ne_zero hp (by decide) (by decide)) with hform | hterminal
  · exact Or.inl hform
  · exact Or.inr (by simpa only [List.mem_cons, List.not_mem_nil, or_false] using hterminal)

/-- For prime p and a prime or coprime cofactor, 5/p has a three-term
unit-fraction decomposition outside the two terminal classes. -/
theorem decomposition_or_terminal {R : ℕ} (hp : (1 + 121687020 * R).Prime)
    (hR : R.Prime ∨ R.Coprime 106581090) :
    HasSierpinskiDecomposition (1 + 121687020 * R) ∨
      R % 106581090 = 24120889 ∨ R % 106581090 = 77368699 :=
  (normalForm_or_terminal hp hR).imp_left fun hform =>
    (SierpinskiPrimeNormalForm.hasSierpinskiDecomposition_iff_decomposition hp.pos).mpr
      (SierpinskiPrimeNormalForm.decomposition_of_normalForm hp.pos hform)

#print axioms not_prime_at_29
#print axioms not_prime_at_37
#print axioms normalForm_or_terminal
#print axioms decomposition_or_terminal

end Sierpinski437Reduction
