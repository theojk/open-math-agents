import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Prime.Basic

/-! Exhaustive prime-support computation for the pair-modulus filter. -/

namespace SierpinskiPairSupport

/-- The pair products and the final moduli of their complete covers.
The cover module checks that these agree with the actual cover moduli. -/
def pairModuli : List (ℕ × ℕ) :=
  [(6, 168245), (10, 100947), (14, 72105), (22, 1995),
   (38, 26565), (15, 2926), (21, 48070), (33, 887110),
   (57, 19002830), (35, 1067154), (55, 798), (95, 10626),
   (77, 570), (133, 7590), (209, 4830), (437, 106581090)]

/-- The primes that occur in the pair products or their cover moduli. -/
def supportPrimes : List ℕ := [2, 3, 5, 7, 11, 19, 23, 29, 37, 43]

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

def tripleProduct (triple : ℕ × ℕ × ℕ) : ℕ := triple.1 * triple.2.1 * triple.2.2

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
def supportProduct (t : ℕ) : ℕ := Nat.gcd t supportPrimes.prod

private def supportProducts : List ℕ := supportPrimes.sublists.map List.prod

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
/-- Exhaustive check on the 1,024 subsets, independent of the index arithmetic. -/
private theorem support_table :
    (supportProducts.all fun r => decide (PassesPairFilter r ↔ HasMinimalTriple r)) = true := by
  decide +kernel

private theorem gcd_prod_cons (t a : ℕ) (as : List ℕ) (ha : a.Coprime as.prod) :
    t.gcd (a * as.prod) = t.gcd a * t.gcd as.prod := by
  apply Nat.dvd_antisymm
  · have hd := Nat.dvd_gcd_mul_gcd_iff_dvd_mul.mpr
      (Nat.gcd_dvd_right t (a * as.prod))
    exact hd.trans (Nat.mul_dvd_mul
      (Nat.gcd_dvd_gcd_of_dvd_left _ (Nat.gcd_dvd_left _ _))
      (Nat.gcd_dvd_gcd_of_dvd_left _ (Nat.gcd_dvd_left _ _)))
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

/-- Every index has a representative among the products of subsets of the listed primes. -/
theorem supportProduct_mem (t : ℕ) :
    supportProduct t ∈ supportPrimes.sublists.map List.prod := by
  rw [supportProduct, gcd_prod_eq_filter_prod t supportPrimes (by decide) (by decide)]
  exact List.mem_map.mpr ⟨_, List.mem_sublists.mpr List.filter_sublist, rfl⟩

/-- The complete finite filter is equivalent to containing a listed triple
on the squarefree support of any index. -/
theorem passesPairFilter_iff_hasMinimalTriple_support (t : ℕ) :
    PassesPairFilter (supportProduct t) ↔ HasMinimalTriple (supportProduct t) :=
  of_decide_eq_true (List.all_eq_true.mp support_table _ (supportProduct_mem t))

/-- Each pair product and cover modulus divide the support-prime product and are coprime. -/
theorem pair_coprime_and_dvd_supportPrimes {pair : ℕ × ℕ} (h : pair ∈ pairModuli) :
    pair.1.Coprime pair.2 ∧ pair.1 ∣ supportPrimes.prod ∧ pair.2 ∣ supportPrimes.prod :=
  (by decide : ∀ pair ∈ pairModuli,
    pair.1.Coprime pair.2 ∧ pair.1 ∣ supportPrimes.prod ∧ pair.2 ∣ supportPrimes.prod) pair h

/-- For an active pair, testing the cofactor against its modulus is equivalent
to testing the squarefree support product against that modulus. -/
theorem coprime_cofactor_iff_support {d m r : ℕ} (h : (d, m) ∈ pairModuli) :
    r.Coprime m ↔ (supportProduct (d * r)).Coprime m := by
  obtain ⟨hdm, _, hmU⟩ := pair_coprime_and_dvd_supportPrimes h
  rw [supportProduct, Nat.coprime_iff_gcd_eq_one (m := Nat.gcd (d * r) supportPrimes.prod),
    Nat.gcd_assoc, Nat.gcd_eq_right_iff_dvd.mpr hmU, ← Nat.coprime_iff_gcd_eq_one,
    Nat.coprime_mul_iff_left]
  exact ⟨fun hr => ⟨hdm, hr⟩, And.right⟩

#print axioms passesPairFilter_iff_hasMinimalTriple_support
#print axioms coprime_cofactor_iff_support

end SierpinskiPairSupport
