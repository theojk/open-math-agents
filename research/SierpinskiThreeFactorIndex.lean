import SierpinskiTwoPrimeIndexCover
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-! # Indices with at most three prime factors, counted with multiplicity

The listed-pair certificates cover every prime `1 + 278460 * t` whose index `t`
has a listed pair `q, r` and a cofactor `w` that is prime, with one exception: the
pair `(19, 23)` (product `437`). The `437` case is taken as a hypothesis,
`Prime437Cofactor`, so this file does not depend on the theorem that will prove it.

Main results (each takes `h437 : Prime437Cofactor`):

* `normalForm_of_listed_pair_mul_prime`: a listed pair times any prime.
* `normalForm_of_index_cardFactors_le_three`: every index `t` with
  `t.primeFactorsList.length ≤ 3`.
* `normalForm_of_three_prime_product`: `t = a * b * c` with `a, b, c` prime,
  repetitions allowed.
-/

namespace SierpinskiThreeFactorIndex

open SierpinskiFiveCofactor (NormalForm)
open SierpinskiFactorPairCover (moduli normalForm_of_ne437)
open SierpinskiIndexFactorSupport (pairs IsListedPair pair_primes residual_of_no_normalForm)
open ArithmeticFunction (cardFactors cardFactors_mul cardFactors_apply cardFactors_apply_prime)

/-- Interface for the `437 = 19 * 23` pair: for every prime `s` such that
`1 + (278460 * 437) * s` is prime, that prime has a normal form. -/
def Prime437Cofactor : Prop :=
  ∀ s : ℕ, s.Prime → (1 + (278460 * 437) * s).Prime → NormalForm (1 + (278460 * 437) * s)

/-! ## A listed pair times a prime -/

private theorem normalForm_of_ordered_pair_mul_prime (h437 : Prime437Cofactor) {q r s : ℕ}
    (h : (q, r) ∈ pairs) (hs : s.Prime) (hp : (1 + 278460 * ((q * r) * s)).Prime) :
    NormalForm (1 + 278460 * ((q * r) * s)) := by
  rw [← Nat.mul_assoc] at hp ⊢
  by_cases hd : q * r = 437
  · rw [hd] at hp ⊢
    exact h437 s hs hp
  · have hmod : ∀ z ∈ pairs, ∃ dm ∈ moduli, dm.1 = z.1 * z.2 := by decide
    obtain ⟨⟨d, m⟩, hm, he⟩ := hmod (q, r) h
    change d = q * r at he
    subst d
    exact normalForm_of_ne437 hm hd hp (Or.inl hs)

/-- A listed pair times any prime has a normal form, whenever the `437` case holds. -/
theorem normalForm_of_listed_pair_mul_prime (h437 : Prime437Cofactor) {q r s : ℕ}
    (h : IsListedPair q r) (hs : s.Prime) (hp : (1 + 278460 * ((q * r) * s)).Prime) :
    NormalForm (1 + 278460 * ((q * r) * s)) := by
  rcases h with h | h
  · exact normalForm_of_ordered_pair_mul_prime h437 h hs hp
  · rw [Nat.mul_comm q r] at hp ⊢
    exact normalForm_of_ordered_pair_mul_prime h437 h hs hp

/-! ## Counting prime factors with multiplicity -/

/-- A number greater than one with at most one prime factor (with multiplicity) is prime. -/
private theorem prime_of_cardFactors_le_one {w : ℕ} (hw : 1 < w) (h : cardFactors w ≤ 1) :
    w.Prime := by
  by_contra hnp
  obtain ⟨p, hp, u, hu⟩ : ∃ p, p.Prime ∧ ∃ u, w = p * u := by
    obtain ⟨u, hu⟩ := Nat.minFac_dvd w
    exact ⟨w.minFac, Nat.minFac_prime (by omega), u, hu⟩
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [Nat.mul_zero] at hu
    omega
  have hu1 : u ≠ 1 := by
    rintro rfl
    rw [Nat.mul_one] at hu
    exact hnp (by rw [hu]; exact hp)
  obtain ⟨q, hq, v, hv⟩ : ∃ q, q.Prime ∧ ∃ v, u = q * v := by
    obtain ⟨v, hv⟩ := Nat.minFac_dvd u
    exact ⟨u.minFac, Nat.minFac_prime hu1, v, hv⟩
  have hv0 : v ≠ 0 := by
    rintro rfl
    rw [Nat.mul_zero] at hv
    exact hu0 hv
  have hw1 : cardFactors w = cardFactors p + cardFactors u := by
    rw [hu, cardFactors_mul hp.ne_zero hu0]
  have hu2 : cardFactors u = cardFactors q + cardFactors v := by
    rw [hv, cardFactors_mul hq.ne_zero hv0]
  have hp1 := cardFactors_apply_prime hp
  have hq1 := cardFactors_apply_prime hq
  omega

/-- Every prime in the residual progression whose index has at most three prime factors,
counted with multiplicity, has a normal form, whenever the `437` case holds. -/
theorem normalForm_of_index_cardFactors_le_three (h437 : Prime437Cofactor) {t : ℕ}
    (hp : (1 + 278460 * t).Prime) (h3 : t.primeFactorsList.length ≤ 3) :
    NormalForm (1 + 278460 * t) := by
  by_contra hf
  obtain ⟨q, r, w, hpair, hw, ht⟩ := residual_of_no_normalForm hp hf
  obtain ⟨hq, hr, -⟩ := pair_primes hpair
  have hw0 : w ≠ 0 := by omega
  have hcf : cardFactors t = cardFactors q + cardFactors r + cardFactors w := by
    rw [ht, cardFactors_mul (Nat.mul_ne_zero hq.ne_zero hr.ne_zero) hw0,
      cardFactors_mul hq.ne_zero hr.ne_zero]
  have hle : cardFactors t ≤ 3 := by
    rw [cardFactors_apply]
    exact h3
  have hq1 := cardFactors_apply_prime hq
  have hr1 := cardFactors_apply_prime hr
  have hwp : w.Prime := prime_of_cardFactors_le_one hw (by omega)
  rw [ht] at hp hf
  exact hf (normalForm_of_listed_pair_mul_prime h437 hpair hwp hp)

/-- Three prime factors, repetitions allowed. -/
theorem normalForm_of_three_prime_product (h437 : Prime437Cofactor) {a b c : ℕ}
    (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hp : (1 + 278460 * (a * b * c)).Prime) :
    NormalForm (1 + 278460 * (a * b * c)) := by
  apply normalForm_of_index_cardFactors_le_three h437 hp
  have e1 := cardFactors_mul (Nat.mul_ne_zero ha.ne_zero hb.ne_zero) hc.ne_zero
  have e2 := cardFactors_mul ha.ne_zero hb.ne_zero
  have ea := cardFactors_apply_prime ha
  have eb := cardFactors_apply_prime hb
  have ec := cardFactors_apply_prime hc
  have hlen : cardFactors (a * b * c) ≤ 3 := by omega
  rw [cardFactors_apply] at hlen
  exact hlen

/-- At most two distinct primes (any multiplicities), or at most three prime factors with
multiplicity. -/
theorem normalForm_of_index_few_factors (h437 : Prime437Cofactor) {t : ℕ}
    (hp : (1 + 278460 * t).Prime)
    (h : t.primeFactors.card ≤ 2 ∨ t.primeFactorsList.length ≤ 3) :
    NormalForm (1 + 278460 * t) := by
  rcases h with h | h
  · exact SierpinskiTwoPrimeIndexCover.normalForm_of_index_at_most_two_prime_factors hp h
  · exact normalForm_of_index_cardFactors_le_three h437 hp h

#print axioms normalForm_of_listed_pair_mul_prime
#print axioms normalForm_of_index_cardFactors_le_three
#print axioms normalForm_of_three_prime_product
#print axioms normalForm_of_index_few_factors

end SierpinskiThreeFactorIndex
