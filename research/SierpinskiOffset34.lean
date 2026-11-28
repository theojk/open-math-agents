import SierpinskiSignedDivisors
import SierpinskiSevenFactors
import Lean.Elab.Tactic.Omega

/-! Signed-divisor witnesses at offset 34 for the two linear quotients. -/

namespace SierpinskiOffset34

open SierpinskiSignedDivisors

def badResidues : List Nat := [1, 3, 5, 7, 9, 11, 15, 19, 23, 25, 31]

theorem residue_table : inverseResidueTable 34 [7] badResidues = true := by
  decide +kernel

theorem quotient_residue_pair {Q d e : Nat} (hde : Q = d * e) (hQ : Q % 34 = 1)
    (hd : d % 34 ∉ badResidues) :
    ∃ a b, (a, b) ∈ residuePairs 34 [7, d, e] ∧ (a + b) % 34 = 0 :=
  residuePair_of_inverseResidueTable (by decide) residue_table (hde ▸ hQ) hd

/-- The two assigned products use each factor at most once and fit the budget `7 * Q`. -/
theorem quotient_witness {Q d e : Nat} (hde : Q = d * e) (hQ : Q % 34 = 1)
    (hd : d % 34 ∉ badResidues) :
    ∃ a b, Assignment [7, d, e] a b ∧ (a + b) % 34 = 0 ∧ a * b ∣ 7 * Q := by
  obtain ⟨r, s, hrs, hsum⟩ := quotient_residue_pair hde hQ hd
  obtain ⟨a, b, hab, heq⟩ := mem_residuePairs_iff.mp hrs
  cases heq
  refine ⟨a, b, hab, ?_, ?_⟩
  · simpa only [Nat.add_mod a b 34] using hsum
  · simpa [hde, Nat.mul_assoc] using hab.mul_dvd_prod

/-- The same quotient criterion gives a normal form for either numerator. -/
theorem normalForm_of_divisor {p Q d : Nat} (hQ : Q % 34 = 1)
    (hd : d ∣ Q) (hres : d % 34 ∉ badResidues)
    (hnum : p + 34 = 35 * Q ∨ p * 34 + 1 = 35 * Q) : NormalForm p := by
  obtain ⟨e, hde⟩ := hd
  obtain ⟨a, b, hab, hsum⟩ := quotient_residue_pair hde hQ hres
  have hbudget : [7, d, e].prod ∣ 7 * Q := by simp [hde]
  have hscaled : 5 * (7 * Q) = p + 34 ∨ 5 * (7 * Q) = p * 34 + 1 :=
    hnum.imp (by omega) (by omega)
  exact normalForm_of_residuePair (by decide) (by omega) hbudget hab hsum hscaled

def typeIQuotient (p : Nat) : Nat := (p * 34 + 1) / 35

def typeIIQuotient (p : Nat) : Nat := (p + 34) / 35

theorem typeI_normalization {p : Nat} (hp : p % 278460 = 1) :
    p * 34 + 1 = 35 * typeIQuotient p ∧ typeIQuotient p % 34 = 1 := by
  unfold typeIQuotient
  omega

theorem typeII_normalization {p : Nat} (hp : p % 278460 = 1) :
    p + 34 = 35 * typeIIQuotient p ∧ typeIIQuotient p % 34 = 1 := by
  unfold typeIIQuotient
  omega

theorem normalForm_of_typeIDivisor {p d : Nat} (hp : p % 278460 = 1)
    (hd : d ∣ typeIQuotient p) (hres : d % 34 ∉ badResidues) : NormalForm p :=
  normalForm_of_divisor (typeI_normalization hp).2 hd hres (.inr (typeI_normalization hp).1)

theorem normalForm_of_typeIIDivisor {p d : Nat} (hp : p % 278460 = 1)
    (hd : d ∣ typeIIQuotient p) (hres : d % 34 ∉ badResidues) : NormalForm p :=
  normalForm_of_divisor (typeII_normalization hp).2 hd hres (.inl (typeII_normalization hp).1)

/-- The fourth frontier of the subset-product search, with each residue set listed once. -/
private def fourthFrontier : List (List Nat) :=
  [[1, 3, 5, 7, 9, 11, 15, 19, 23, 25, 31],
   [1, 3, 9, 19, 23],
   [1, 3, 5, 7, 15, 23, 25],
   [1, 3, 5, 7, 11, 15, 23, 25, 31],
   [1, 5, 7, 23, 25],
   [1, 5, 7, 15, 23, 25],
   [1, 5, 7, 15, 25],
   [1, 3, 5, 7, 15, 25],
   [1, 3, 5, 7, 15],
   [1, 5, 7, 9, 11, 19, 31],
   [1, 5, 9, 11, 19, 31],
   [1, 7, 9, 11, 19, 31],
   [1, 5, 11, 19, 31],
   [1, 9, 11, 19, 31],
   [1, 7, 9, 11, 31]]

open SierpinskiSevenFactors in
theorem no_seven_step_path : survives 34 badResidues.tail 7 [1] = false := by
  have hfour : frontier 34 badResidues.tail 4 [[1]] = fourthFrontier := by decide +kernel
  have hthree : frontier 34 badResidues.tail 3 fourthFrontier = [] := by decide +kernel
  apply no_path_of_empty_frontier (states := [[1]]) (by simp)
  rw [show 7 = 4 + 3 by rfl, frontier_add, hfour]
  exact hthree

/-- Seven factor occurrences of residue different from 1 force a nonexceptional divisor. -/
theorem exists_dvd_not_bad_of_seven_factors {Q : Nat} {xs : List Nat}
    (hlen : xs.length = 7) (hprod : xs.prod ∣ Q)
    (hne : ∀ x ∈ xs, x % 34 ≠ 1) :
    ∃ d, d ∣ Q ∧ d % 34 ∉ badResidues :=
  SierpinskiSevenFactors.exists_dvd_not_mem_of_no_path (alphabet := badResidues.tail)
    (by decide) hprod hne (by rw [hlen, no_seven_step_path])

/-- Seven factors of either quotient suffice when each differs from 1 modulo 34. -/
theorem normalForm_of_seven_factors {p Q : Nat} {xs : List Nat} (hp : p % 278460 = 1)
    (hQ : Q = typeIQuotient p ∨ Q = typeIIQuotient p)
    (hlen : xs.length = 7) (hprod : xs.prod ∣ Q)
    (hne : ∀ x ∈ xs, x % 34 ≠ 1) : NormalForm p := by
  obtain ⟨d, hd, hres⟩ := exists_dvd_not_bad_of_seven_factors hlen hprod hne
  rcases hQ with rfl | rfl
  · exact normalForm_of_typeIDivisor hp hd hres
  · exact normalForm_of_typeIIDivisor hp hd hres

theorem example_typeII_q373 :
    373 ∣ typeIIQuotient 402349005103501 ∧ NormalForm 402349005103501 :=
  ⟨by decide, normalForm_of_typeIIDivisor (d := 373) (by decide) (by decide) (by decide)⟩

/-- Explicit denominators from the Type II pair `(1, 373)`. -/
theorem example_decomposition :
    let p := 402349005103501
    let x := 80469801020707
    let y := 954816054147827501184373049
    let z := 356146388197139657941771147277
    5 * x * y * z = p * (y * z + x * z + x * y) := by
  decide

#print axioms residue_table
#print axioms quotient_witness
#print axioms normalForm_of_typeIDivisor
#print axioms normalForm_of_typeIIDivisor
#print axioms no_seven_step_path
#print axioms normalForm_of_seven_factors
#print axioms example_typeII_q373
#print axioms example_decomposition

end SierpinskiOffset34
