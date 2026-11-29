import SierpinskiFactorPairCover
import SierpinskiFactorPairOrbit
import SierpinskiIndexFactorSupport
import Mathlib.Data.Nat.Factorization.Basic

namespace SierpinskiTwoPrimeIndexCover

open SierpinskiFiveCofactor (NormalForm)
open SierpinskiFactorPairCover
  (moduli coprime_of_mem_moduli normalForm_of_ne437 normalForm_or_terminal_437)
open SierpinskiIndexFactorSupport (pairs IsListedPair pair_primes residual_of_no_normalForm)

private theorem powers_coprime {q r m : ℕ} (h : (q * r).Coprime m) (a b : ℕ) :
    (q ^ a * r ^ b).Coprime m := by
  obtain ⟨hq, hr⟩ := Nat.coprime_mul_iff_left.mp h
  exact (hq.pow_left a).mul_left (hr.pow_left b)

private theorem normalForm_of_ordered_pair_powers {q r : ℕ} (h : (q, r) ∈ pairs) (a b : ℕ)
    (hp : (1 + 278460 * ((q * r) * (q ^ a * r ^ b))).Prime) :
    NormalForm (1 + 278460 * ((q * r) * (q ^ a * r ^ b))) := by
  rw [← Nat.mul_assoc] at hp ⊢
  by_cases hd : q * r = 437
  · have hpair : ∀ z ∈ pairs, z.1 * z.2 = 437 → z = (19, 23) := by decide
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hpair (q, r) h hd)
    have hc := powers_coprime (by decide : (19 * 23).Coprime 99330) a b
    exact (normalForm_or_terminal_437 hp (Or.inr hc)).resolve_right
      (SierpinskiFactorPairOrbit.powers_not_mem_terminal a b)
  · have hmod : ∀ z ∈ pairs, ∃ dm ∈ moduli, dm.1 = z.1 * z.2 := by decide
    obtain ⟨⟨d, m⟩, hm, he⟩ := hmod (q, r) h
    change d = q * r at he
    subst d
    exact normalForm_of_ne437 hm hd hp (Or.inr (powers_coprime (coprime_of_mem_moduli hm) a b))

/-- A listed pair covers every cofactor formed from powers of its two primes. -/
theorem normalForm_of_listed_pair_powers {q r : ℕ} (h : IsListedPair q r) (a b : ℕ)
    (hp : (1 + 278460 * ((q * r) * (q ^ a * r ^ b))).Prime) :
    NormalForm (1 + 278460 * ((q * r) * (q ^ a * r ^ b))) := by
  rcases h with h | h
  · exact normalForm_of_ordered_pair_powers h a b hp
  · rw [Nat.mul_comm q r, Nat.mul_comm (q ^ a) (r ^ b)] at hp ⊢
    exact normalForm_of_ordered_pair_powers h b a hp

private theorem eq_powers_of_primeFactors_subset {w q r : ℕ} (hw : w ≠ 0) (hne : q ≠ r)
    (hsub : w.primeFactors ⊆ ({q, r} : Finset ℕ)) :
    w = q ^ w.factorization q * r ^ w.factorization r := by
  calc
    w = ∏ p ∈ w.primeFactors, p ^ w.factorization p := Nat.prod_primeFactors_pow_factorization hw
    _ = ∏ p ∈ ({q, r} : Finset ℕ), p ^ w.factorization p := by
      apply Finset.prod_subset hsub
      intro p _ hnot
      have hz : w.factorization p = 0 := Finsupp.notMem_support_iff.mp hnot
      rw [hz, pow_zero]
    _ = q ^ w.factorization q * r ^ w.factorization r := Finset.prod_pair hne

/-- Every prime in the residual progression whose index has at most two distinct
prime factors has a normal form. -/
theorem normalForm_of_index_at_most_two_prime_factors {t : ℕ}
    (hp : (1 + 278460 * t).Prime) (htwo : t.primeFactors.card ≤ 2) :
    NormalForm (1 + 278460 * t) := by
  by_contra hf
  obtain ⟨q, r, w, hpair, hw, ht⟩ := residual_of_no_normalForm hp hf
  obtain ⟨hq, hr, hne⟩ := pair_primes hpair
  have ht0 : t ≠ 0 := by
    rintro rfl
    exact Nat.not_prime_one (by simpa only [Nat.mul_zero, Nat.add_zero] using hp)
  have hqmem : q ∈ t.primeFactors := hq.mem_primeFactors (by
    rw [ht, Nat.mul_assoc]
    exact dvd_mul_right _ _) ht0
  have hrmem : r ∈ t.primeFactors := hr.mem_primeFactors (by
    rw [ht]
    exact (dvd_mul_left r q).trans (dvd_mul_right _ _)) ht0
  have hsub : ({q, r} : Finset ℕ) ⊆ t.primeFactors := by
    intro p hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl <;> assumption
  have htf : t.primeFactors = {q, r} :=
    (Finset.eq_of_subset_of_card_le hsub (by rwa [Finset.card_pair hne])).symm
  have hwt : w ∣ t := by
    rw [ht]
    exact dvd_mul_left _ _
  have hwf : w.primeFactors ⊆ ({q, r} : Finset ℕ) :=
    htf ▸ Nat.primeFactors_mono hwt ht0
  have he := ht.trans (congrArg ((q * r) * ·) (eq_powers_of_primeFactors_subset (by omega) hne hwf))
  rw [he] at hp hf
  exact hf (normalForm_of_listed_pair_powers hpair _ _ hp)

#print axioms normalForm_of_listed_pair_powers
#print axioms normalForm_of_index_at_most_two_prime_factors

end SierpinskiTwoPrimeIndexCover
