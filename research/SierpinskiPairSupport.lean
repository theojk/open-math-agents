import SierpinskiPairSupportArithmetic
import SierpinskiFourFactorReduction

/-! Transfer the finite prime-support filter to indices of prime denominators
using the complete pair covers. -/

namespace SierpinskiPairSupport

open SierpinskiEgyptianFractionConjecture (HasSierpinskiDecomposition)
open SierpinskiFiveCofactor (NormalForm)

private theorem pairModuli_eq_cover_moduli :
    pairModuli = SierpinskiFactorPairCover.moduli.map (fun (d, m) =>
      (d, if d = 437 then 106581090 else m)) := by
  decide

private theorem normalForm_of_pair_coprime {d m r : ℕ} (h : (d, m) ∈ pairModuli)
    (hp : (1 + (278460 * d) * r).Prime) (hc : r.Coprime m) :
    NormalForm (1 + (278460 * d) * r) := by
  rw [pairModuli_eq_cover_moduli] at h
  obtain ⟨⟨d', m'⟩, hmem, he⟩ := List.mem_map.mp h
  have hd : d' = d := congrArg Prod.fst he
  subst d'
  have hm : (if d = 437 then 106581090 else m') = m := congrArg Prod.snd he
  subst m
  by_cases hd : d = 437
  · subst d
    exact SierpinskiFourFactorReduction.normalForm_of_prime_or_coprime hp
      (Or.inr (by simpa using hc))
  · exact SierpinskiFactorPairCover.normalForm_of_ne437 hmem hd hp
      (Or.inr (by simpa [hd] using hc))

private theorem pairFilter_of_no_normalForm {t : ℕ} (hp : (1 + 278460 * t).Prime)
    (hf : ¬ NormalForm (1 + 278460 * t)) : PassesPairFilter (supportProduct t) := by
  constructor
  · obtain ⟨q, r, w, hqr, _, ht⟩ :=
      SierpinskiIndexFactorSupport.residual_of_no_normalForm hp hf
    have covered : ∀ z ∈ SierpinskiIndexFactorSupport.pairs,
        ∃ pair ∈ pairModuli, pair.1 = z.1 * z.2 := by decide
    have ⟨pair, hpair, he⟩ : ∃ pair ∈ pairModuli, pair.1 = q * r := by
      rcases hqr with hqr | hrq
      · exact covered _ hqr
      · simpa [Nat.mul_comm r q] using covered _ hrq
    refine ⟨pair, hpair, Nat.dvd_gcd ?_ (pair_coprime_and_dvd_supportPrimes hpair).2.1⟩
    rw [he]
    exact ⟨w, ht⟩
  · rintro ⟨d, m⟩ hpair hd hc
    obtain ⟨r, ht⟩ := hd.trans (Nat.gcd_dvd_left t supportPrimes.prod)
    have hrm := (coprime_cofactor_iff_support hpair).mpr (ht ▸ hc)
    have hp' : (1 + (278460 * d) * r).Prime := by simpa [ht, Nat.mul_assoc] using hp
    exact hf (by simpa [ht, Nat.mul_assoc] using normalForm_of_pair_coprime hpair hp' hrm)

/-- Every counterexample index has a listed triple product as a divisor.
The index can have arbitrary exponents and arbitrary primes outside the listed support primes. -/
theorem hasMinimalTriple_of_no_decomposition {t : ℕ} (hp : (1 + 278460 * t).Prime)
    (hf : ¬ HasSierpinskiDecomposition (1 + 278460 * t)) : HasMinimalTriple t := by
  have hn : ¬ NormalForm (1 + 278460 * t) := fun h =>
    hf ((SierpinskiPrimeNormalForm.hasSierpinskiDecomposition_iff_normalForm hp
      (by have := hp.two_le; omega)).mpr h)
  obtain ⟨triple, htriple, hd⟩ :=
    (passesPairFilter_iff_hasMinimalTriple_support t).mp (pairFilter_of_no_normalForm hp hn)
  exact ⟨triple, htriple, hd.trans (Nat.gcd_dvd_left _ _)⟩

#print axioms hasMinimalTriple_of_no_decomposition

end SierpinskiPairSupport
