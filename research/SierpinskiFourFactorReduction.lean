import Sierpinski437Terminal
import Sierpinski437Reduction
import SierpinskiThreeFactorIndex
import SierpinskiThreePrimeIndexReduction

/-! # Unconditional reduction to indices with at least four prime factors

`SierpinskiThreeFactorIndex` proves a normal form for every prime `1 + 278460 * t`
whose index `t` has at most three prime factors, **counted with multiplicity**
(`t.primeFactorsList.length ≤ 3`), under the interface `Prime437Cofactor`.
Two checked external files supply that interface unconditionally:

* `Sierpinski437Reduction.normalForm_or_terminal`: for `R` prime or coprime to
  `106581090`, a prime `1 + 121687020 * R` has a normal form, or `R` lies in one of
  the two terminal residue classes `24120889`, `77368699` modulo `106581090`;
* `Sierpinski437Terminal.normalForm_of_terminal`: the two terminal classes also
  have a normal form.

Here `121687020 = 278460 * 437`.

Main results:

* `normalForm_of_prime_or_coprime`: unconditional normal form for a prime
  denominator `1 + 121687020 * R`, with `R` prime or coprime to `106581090`.
* `prime437Cofactor`: the interface `Prime437Cofactor`, discharged.
* `hasSierpinskiDecomposition_of_primeFactorsList_length_le_three`: unconditional
  official decomposition when `t.primeFactorsList.length ≤ 3`.
* `hasSierpinskiDecomposition_of_three_prime_product`: the case `t = a * b * c`
  with `a, b, c` prime (repetitions allowed).
* `universal_iff_four_prime_factors`, `h2_iff_four_prime_factors`: the official
  conjecture and H2 reduce to indices with `3 ≤ t.primeFactors.card` (three
  distinct primes) **and** `4 ≤ t.primeFactorsList.length` (four prime factors
  counted with multiplicity; not four distinct primes).
-/

namespace SierpinskiFourFactorReduction

open SierpinskiFiveCofactor (NormalForm)
open SierpinskiEgyptianFractionConjecture (HasSierpinskiDecomposition)
open SierpinskiTwelveQuotients (TwelveQuotientsNeutral)
open SierpinskiIndexFactorSupport (Residual)
open SierpinskiThreeFactorIndex (Prime437Cofactor)
open OMA.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R1 (H2)

/-! ## The `437` interface, unconditionally -/

/-- A prime denominator `1 + 121687020 * R` has a normal form whenever `R` is prime or
coprime to `106581090`. -/
theorem normalForm_of_prime_or_coprime {R : ℕ} (hp : (1 + 121687020 * R).Prime)
    (hR : R.Prime ∨ R.Coprime 106581090) : NormalForm (1 + 121687020 * R) := by
  rcases Sierpinski437Reduction.normalForm_or_terminal hp hR with h | h | h
  · exact h
  · exact Sierpinski437Terminal.normalForm_of_terminal (Or.inl h)
  · exact Sierpinski437Terminal.normalForm_of_terminal (Or.inr h)

/-- The interface `Prime437Cofactor` holds unconditionally. -/
theorem prime437Cofactor : Prime437Cofactor := by
  intro s hs hp
  have e : (278460 * 437 : ℕ) = 121687020 := by norm_num
  rw [e] at hp ⊢
  exact normalForm_of_prime_or_coprime hp (Or.inl hs)

/-! ## Indices with at most three prime factors, counted with multiplicity -/

/-- Unconditional normal form when the index has at most three prime factors, counted
with multiplicity. -/
theorem normalForm_of_primeFactorsList_length_le_three {t : ℕ}
    (hp : (1 + 278460 * t).Prime) (h3 : t.primeFactorsList.length ≤ 3) :
    NormalForm (1 + 278460 * t) :=
  SierpinskiThreeFactorIndex.normalForm_of_index_cardFactors_le_three prime437Cofactor hp h3

/-- Unconditional official decomposition when the index has at most three prime factors,
counted with multiplicity. -/
theorem hasSierpinskiDecomposition_of_primeFactorsList_length_le_three {t : ℕ}
    (hp : (1 + 278460 * t).Prime) (h3 : t.primeFactorsList.length ≤ 3) :
    HasSierpinskiDecomposition (1 + 278460 * t) := by
  have hp2 := hp.two_le
  exact (SierpinskiPrimeNormalForm.hasSierpinskiDecomposition_iff_normalForm hp (by omega)).mpr
    (normalForm_of_primeFactorsList_length_le_three hp h3)

/-- Unconditional normal form for `t = a * b * c` with `a, b, c` prime (repetitions
allowed). -/
theorem normalForm_of_three_prime_product {a b c : ℕ}
    (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hp : (1 + 278460 * (a * b * c)).Prime) :
    NormalForm (1 + 278460 * (a * b * c)) :=
  SierpinskiThreeFactorIndex.normalForm_of_three_prime_product prime437Cofactor ha hb hc hp

/-- Unconditional official decomposition for `t = a * b * c` with `a, b, c` prime
(repetitions allowed). -/
theorem hasSierpinskiDecomposition_of_three_prime_product {a b c : ℕ}
    (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hp : (1 + 278460 * (a * b * c)).Prime) :
    HasSierpinskiDecomposition (1 + 278460 * (a * b * c)) := by
  have hp2 := hp.two_le
  exact (SierpinskiPrimeNormalForm.hasSierpinskiDecomposition_iff_normalForm hp (by omega)).mpr
    (normalForm_of_three_prime_product ha hb hc hp)

/-! ## The reduction -/

private theorem decomposition_of_four_factor_case {t : ℕ}
    (hp : (1 + 278460 * t).Prime)
    (h : 4 ≤ t.primeFactorsList.length → HasSierpinskiDecomposition (1 + 278460 * t)) :
    HasSierpinskiDecomposition (1 + 278460 * t) := by
  by_cases ht : 4 ≤ t.primeFactorsList.length
  · exact h ht
  · exact hasSierpinskiDecomposition_of_primeFactorsList_length_le_three hp (by omega)

/-- The official conjecture reduces to twelve-neutral primes with a listed pair whose index
has at least three distinct prime factors (`3 ≤ t.primeFactors.card`) and at least four prime
factors counted with multiplicity (`4 ≤ t.primeFactorsList.length`). -/
theorem universal_iff_four_prime_factors :
    (type_of% @SierpinskiEgyptianFractionConjecture.sierpinski_egyptian_fraction_conjecture) ↔
      ∀ t : ℕ, (1 + 278460 * t).Prime → TwelveQuotientsNeutral (1 + 278460 * t) →
        Residual t → 3 ≤ t.primeFactors.card → 4 ≤ t.primeFactorsList.length →
        HasSierpinskiDecomposition (1 + 278460 * t) := by
  refine (SierpinskiThreePrimeIndexReduction.universal_iff_three_distinct_prime_factors).trans ?_
  constructor
  · intro h t hp hn hr h3 _
    exact h t hp hn hr h3
  · intro h t hp hn hr h3
    exact decomposition_of_four_factor_case hp (h t hp hn hr h3)

/-- H2 has the same index restriction (three distinct prime factors and four prime factors
counted with multiplicity) and retains its cofactor hypothesis. -/
theorem h2_iff_four_prime_factors :
    H2 ↔ ∀ t : ℕ, (1 + 278460 * t).Prime → ¬ ((1 + 278460 * t + 4) / 5).Prime →
      TwelveQuotientsNeutral (1 + 278460 * t) → Residual t → 3 ≤ t.primeFactors.card →
      4 ≤ t.primeFactorsList.length → HasSierpinskiDecomposition (1 + 278460 * t) := by
  refine (SierpinskiThreePrimeIndexReduction.h2_iff_three_distinct_prime_factors).trans ?_
  constructor
  · intro h t hp hc hn hr h3 _
    exact h t hp hc hn hr h3
  · intro h t hp hc hn hr h3
    exact decomposition_of_four_factor_case hp (h t hp hc hn hr h3)

#print axioms normalForm_of_prime_or_coprime
#print axioms prime437Cofactor
#print axioms normalForm_of_primeFactorsList_length_le_three
#print axioms hasSierpinskiDecomposition_of_primeFactorsList_length_le_three
#print axioms normalForm_of_three_prime_product
#print axioms hasSierpinskiDecomposition_of_three_prime_product
#print axioms universal_iff_four_prime_factors
#print axioms h2_iff_four_prime_factors

end SierpinskiFourFactorReduction
