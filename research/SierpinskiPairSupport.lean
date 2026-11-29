import SierpinskiFourFactorReduction
import Mathlib.Data.List.Sublists

/-! The finite prime-support filter from `SierpinskiPairSupport.md`.
The support table is checked on squarefree products of the ten relevant primes.
The divisibility and cover arguments transfer it to every natural index. -/

namespace SierpinskiPairSupport

open SierpinskiEgyptianFractionConjecture (HasSierpinskiDecomposition)
open SierpinskiFiveCofactor (NormalForm)

/-- The pair products and the final moduli of their complete covers. -/
def pairModuli : List (ℕ × ℕ) :=
  SierpinskiFactorPairCover.moduli.map fun (d, m) =>
    (d, if d = 437 then 106581090 else m)

/-- The primes that occur in the pair products or their cover moduli. -/
def universe : List ℕ := [2, 3, 5, 7, 11, 19, 23, 29, 37, 43]

/-- The 38 minimal supports for the pair-modulus filter. -/
def minimalTriples : List (ℕ × ℕ × ℕ) :=
  [(2, 3, 5), (2, 3, 7), (2, 3, 11), (2, 3, 19), (2, 3, 23),
   (2, 5, 7), (2, 5, 11), (2, 5, 19), (2, 5, 23), (2, 7, 11),
   (2, 7, 19), (2, 7, 23), (2, 11, 19), (2, 19, 23),
   (3, 5, 7), (3, 5, 11), (3, 5, 19), (3, 7, 11), (3, 7, 19),
   (3, 7, 23), (3, 11, 19), (3, 11, 23), (3, 11, 29), (3, 19, 23),
   (3, 19, 29), (3, 19, 37), (5, 7, 11), (5, 7, 19), (5, 7, 23),
   (5, 7, 37), (5, 11, 19), (5, 19, 23), (7, 11, 19), (7, 19, 23),
   (11, 19, 23), (19, 23, 29), (19, 23, 37), (19, 23, 43)]

def tripleProduct (a, b, c : ℕ × ℕ × ℕ) : ℕ := a * b * c

/-- Some listed triple product divides the index. -/
def HasMinimalTriple (t : ℕ) : Prop :=
  ∃ triple ∈ minimalTriples, tripleProduct triple ∣ t

private instance (t : ℕ) : Decidable (HasMinimalTriple t) := by
  unfold HasMinimalTriple
  infer_instance

/-- At least one pair is active, and every active pair has a prime obstruction. -/
def PassesPairFilter (r : ℕ) : Prop :=
  (∃ pair ∈ pairModuli, pair.1 ∣ r) ∧
    ∀ pair ∈ pairModuli, pair.1 ∣ r → ¬ r.Coprime pair.2

private instance (r : ℕ) : Decidable (PassesPairFilter r) := by
  unfold PassesPairFilter
  infer_instance

/-- The squarefree product representing the support of an index. -/
def supportProduct (t : ℕ) : ℕ := Nat.gcd t universe.prod

private def supportProducts : List ℕ := universe.sublists.map List.prod

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
/-- Exhaustive check on the 1,024 subsets, independent of the index arithmetic. -/
private theorem support_table :
    ∀ r ∈ supportProducts, PassesPairFilter r ↔ HasMinimalTriple r := by
  decide

private theorem gcd_prod_cons (t a : ℕ) (as : List ℕ) (ha : a.Coprime as.prod) :
    t.gcd (a * as.prod) = t.gcd a * t.gcd as.prod := by
  apply Nat.dvd_antisymm
  · have hd := (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime ha).mpr
      (Nat.gcd_dvd_right t (a * as.prod))
    rw [← hd]
    exact Nat.mul_dvd_mul (Nat.gcd_dvd_gcd_of_dvd_left _ (Nat.gcd_dvd_left _ _))
      (Nat.gcd_dvd_gcd_of_dvd_left _ (Nat.gcd_dvd_left _ _))
  · exact Nat.dvd_gcd
      ((ha.gcd_both t t).mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _))
      (Nat.mul_dvd_mul (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _))

private theorem gcd_prod_eq_filter_prod (t : ℕ) (as : List ℕ)
    (hcop : as.Pairwise Nat.Coprime) (hp : ∀ a ∈ as, a.Prime) :
    t.gcd as.prod = (as.filter fun a => decide (a ∣ t)).prod := by
  induction as with
  | nil => simp
  | cons a as ih =>
    obtain ⟨ha, has⟩ := List.pairwise_cons.mp hcop
    have hprime := hp a List.mem_cons_self
    rw [List.prod_cons, gcd_prod_cons t a as (Nat.coprime_list_prod_right_iff.mpr ha),
      ih has (fun b hb => hp b (List.mem_cons_of_mem a hb))]
    by_cases hd : a ∣ t
    · have hg : t.gcd a = a :=
        Nat.dvd_antisymm (Nat.gcd_dvd_right _ _) (Nat.dvd_gcd hd dvd_rfl)
      simp [hd, hg]
    · have hg : t.gcd a = 1 := (hprime.coprime_iff_not_dvd.mpr hd).symm.gcd_eq_one
      simp [hd, hg]

/-- Every index has a representative among the products of subsets of the universe. -/
theorem supportProduct_mem (t : ℕ) :
    supportProduct t ∈ universe.sublists.map List.prod := by
  rw [supportProduct, gcd_prod_eq_filter_prod t universe (by decide) (by decide)]
  exact List.mem_map.mpr ⟨_, List.mem_sublists.mpr (List.filter_sublist _), rfl⟩

/-- The complete finite filter is equivalent to containing a listed triple
on the squarefree support of any index. -/
theorem passesPairFilter_iff_hasMinimalTriple_support (t : ℕ) :
    PassesPairFilter (supportProduct t) ↔ HasMinimalTriple (supportProduct t) :=
  support_table _ (supportProduct_mem t)

private theorem pair_coprime_and_dvd_universe {pair : ℕ × ℕ} (h : pair ∈ pairModuli) :
    pair.1.Coprime pair.2 ∧ pair.1 ∣ universe.prod ∧ pair.2 ∣ universe.prod :=
  (by decide : ∀ pair ∈ pairModuli,
    pair.1.Coprime pair.2 ∧ pair.1 ∣ universe.prod ∧ pair.2 ∣ universe.prod) pair h

private theorem normalForm_of_pair_coprime {d m r : ℕ} (h : (d, m) ∈ pairModuli)
    (hp : (1 + (278460 * d) * r).Prime) (hc : r.Coprime m) :
    NormalForm (1 + (278460 * d) * r) := by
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

/-- For an active pair, testing the cofactor against its modulus is equivalent
to testing the squarefree support product against that modulus. -/
theorem coprime_cofactor_iff_support {d m r : ℕ} (h : (d, m) ∈ pairModuli) :
    r.Coprime m ↔ (supportProduct (d * r)).Coprime m := by
  obtain ⟨hdm, _, hmU⟩ := pair_coprime_and_dvd_universe h
  rw [supportProduct, Nat.coprime_iff_gcd_eq_one (m := Nat.gcd (d * r) universe.prod),
    Nat.gcd_assoc, Nat.gcd_eq_right_iff_dvd.mpr hmU, ← Nat.coprime_iff_gcd_eq_one,
    Nat.coprime_mul_iff_left]
  exact ⟨fun hr => ⟨hdm, hr⟩, And.right⟩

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
    refine ⟨pair, hpair, Nat.dvd_gcd ?_ (pair_coprime_and_dvd_universe hpair).2.1⟩
    rw [he]
    exact ⟨w, ht⟩
  · rintro ⟨d, m⟩ hpair hd hc
    obtain ⟨r, ht⟩ := hd.trans (Nat.gcd_dvd_left t universe.prod)
    have hrm := (coprime_cofactor_iff_support hpair).mpr (ht ▸ hc)
    have hp' : (1 + (278460 * d) * r).Prime := by simpa [ht, Nat.mul_assoc] using hp
    exact hf (by simpa [ht, Nat.mul_assoc] using normalForm_of_pair_coprime hpair hp' hrm)

/-- Every counterexample index has a listed triple product as a divisor.
The index can have arbitrary exponents and arbitrary primes outside the universe. -/
theorem hasMinimalTriple_of_no_decomposition {t : ℕ} (hp : (1 + 278460 * t).Prime)
    (hf : ¬ HasSierpinskiDecomposition (1 + 278460 * t)) : HasMinimalTriple t := by
  have hn : ¬ NormalForm (1 + 278460 * t) := fun h =>
    hf ((SierpinskiPrimeNormalForm.hasSierpinskiDecomposition_iff_normalForm hp
      (by have := hp.two_le; omega)).mpr h)
  obtain ⟨triple, htriple, hd⟩ :=
    (passesPairFilter_iff_hasMinimalTriple_support t).mp (pairFilter_of_no_normalForm hp hn)
  exact ⟨triple, htriple, hd.trans (Nat.gcd_dvd_left _ _)⟩

#print axioms passesPairFilter_iff_hasMinimalTriple_support
#print axioms coprime_cofactor_iff_support
#print axioms hasMinimalTriple_of_no_decomposition

end SierpinskiPairSupport
