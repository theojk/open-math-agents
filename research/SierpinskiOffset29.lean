import SierpinskiPrimeNormalForm
import SierpinskiSevenFactors
import Mathlib.Data.Nat.ModEq

/-! Offset 29 witnesses for the two linear quotients on the class `p % 30 = 1`. -/

namespace SierpinskiOffset29

open SierpinskiEgyptianFractionConjecture (HasSierpinskiDecomposition)
open SierpinskiPrimeNormalForm (NormalForm Decomposition decomposition_of_normalForm
  hasSierpinskiDecomposition_iff_decomposition)

def typeIQuotient (p : ℕ) : ℕ := (29 * p + 1) / 30

def typeIIQuotient (p : ℕ) : ℕ := (p + 29) / 30

theorem typeI_exact {p : ℕ} (hp : p % 30 = 1) :
    29 * p + 1 = 30 * typeIQuotient p := by
  unfold typeIQuotient
  omega

theorem typeII_exact {p : ℕ} (hp : p % 30 = 1) :
    p + 29 = 30 * typeIIQuotient p := by
  unfold typeIIQuotient
  omega

theorem typeIQuotient_mod {p : ℕ} (hp : p % 30 = 1) :
    typeIQuotient p % 29 = 1 := by
  have h := typeI_exact hp
  omega

def badResidues : List ℕ := [1, 2, 4, 5, 6, 7, 8, 11, 15, 18, 21, 22, 25]

def multipliers : List ℕ := [1, 2, 3, 6]

/-- Ordered factor pairs that use each factor at most once. -/
def factorPairs (d e : ℕ) : List (ℕ × ℕ) :=
  [(d, 1), (e, 1), (d, e), (1, d), (1, e), (e, d)]

private def hasWitness (d e : Fin 29) : Bool :=
  multipliers.any fun i =>
    multipliers.any fun j =>
      (6 % (i * j) == 0) &&
        (factorPairs d.val e.val).any fun (a, b) => (i * a + j * b) % 29 == 0

private theorem residue_table :
    ((List.finRange 29).all fun d =>
      (List.finRange 29).all fun e =>
        if (d.val * e.val) % 29 = 1 ∧ d.val ∉ badResidues then hasWitness d e
        else true) = true := by
  decide +kernel

/-- The table checks all pairs of mutually inverse residues modulo 29. -/
theorem residue_witness (d e : Fin 29) (hinv : (d.val * e.val) % 29 = 1)
    (hd : d.val ∉ badResidues) :
    ∃ i j a b : ℕ, i ∈ multipliers ∧ j ∈ multipliers ∧ i * j ∣ 6 ∧
      (a, b) ∈ factorPairs d.val e.val ∧ 29 ∣ i * a + j * b := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp residue_table d (List.mem_finRange d))
    e (List.mem_finRange e)
  have hpair : (d.val * e.val) % 29 = 1 ∧ d.val ∉ badResidues := ⟨hinv, hd⟩
  have hw : hasWitness d e = true := by simpa only [if_pos hpair] using h
  unfold hasWitness at hw
  obtain ⟨i, hi, hw⟩ := List.any_eq_true.mp hw
  obtain ⟨j, hj, hw⟩ := List.any_eq_true.mp hw
  obtain ⟨hij, hw⟩ := Bool.and_eq_true_iff.mp hw
  obtain ⟨⟨a, b⟩, hab, hsum⟩ := List.any_eq_true.mp hw
  exact ⟨i, j, a, b, hi, hj, Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hij), hab,
    Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hsum)⟩

/-- Lift the finite witness to a choice of factors of the natural-number quotient. -/
theorem quotient_witness {d e : ℕ} (hinv : (d * e) % 29 = 1)
    (hd : d % 29 ∉ badResidues) :
    ∃ i j a b : ℕ, i ∈ multipliers ∧ j ∈ multipliers ∧ i * j ∣ 6 ∧
      (a, b) ∈ factorPairs d e ∧ 29 ∣ i * a + j * b := by
  let d' : Fin 29 := ⟨d % 29, Nat.mod_lt _ (by decide)⟩
  let e' : Fin 29 := ⟨e % 29, Nat.mod_lt _ (by decide)⟩
  have hinv' : (d'.val * e'.val) % 29 = 1 := (Nat.mul_mod d e 29).symm.trans hinv
  obtain ⟨i, j, a', b', hi, hj, hij, hab', hsum⟩ := residue_witness d' e' hinv' hd
  have hmap : (factorPairs d e).map (fun (a, b) => (a % 29, b % 29)) =
      factorPairs d'.val e'.val := rfl
  rw [← hmap, List.mem_map] at hab'
  obtain ⟨⟨a, b⟩, hab, hab'⟩ := hab'
  cases hab'
  have hmod := ((Nat.mod_modEq a 29).mul_left i).add ((Nat.mod_modEq b 29).mul_left j)
  exact ⟨i, j, a, b, hi, hj, hij, hab,
    Nat.dvd_of_mod_eq_zero (Eq.trans (Eq.symm hmod) (Nat.mod_eq_zero_of_dvd hsum))⟩

private theorem factorPair_properties {d e a b : ℕ} (hd : 0 < d) (he : 0 < e)
    (hab : (a, b) ∈ factorPairs d e) : 0 < a ∧ 0 < b ∧ a * b ∣ d * e := by
  simp only [factorPairs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hab
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp [hd, he, dvd_mul_left, mul_comm]

/-- A valid factor pair and multiplier pair give an offset 29 witness for either numerator. -/
theorem normalForm_of_factorPair {p d e i j a b : ℕ} (hd : 0 < d) (he : 0 < e)
    (hi : 0 < i) (hj : 0 < j) (hij : i * j ∣ 6)
    (hab : (a, b) ∈ factorPairs d e) (hsum : 29 ∣ i * a + j * b)
    (hnum : p + 29 = 30 * (d * e) ∨ 29 * p + 1 = 30 * (d * e)) :
    NormalForm p := by
  obtain ⟨ha, hb, hprod⟩ := factorPair_properties hd he hab
  have hdiv : 5 * (i * a) * (j * b) ∣ 30 * (d * e) := by
    rw [show 5 * (i * a) * (j * b) = 5 * (i * j) * (a * b) by ac_rfl]
    exact Nat.mul_dvd_mul (Nat.mul_dvd_mul_left 5 hij) hprod
  refine ⟨i * a, j * b, 29, Nat.mul_pos hi ha, Nat.mul_pos hj hb, by decide, hsum, ?_⟩
  rcases hnum with h | h
  · exact Or.inl (by rw [h]; exact hdiv)
  · exact Or.inr (by rw [mul_comm p 29, h]; exact hdiv)

private theorem multiplier_pos {i : ℕ} (hi : i ∈ multipliers) : 0 < i := by
  simp [multipliers] at hi
  rcases hi with rfl | rfl | rfl | rfl <;> decide

theorem normalForm_of_typeIDivisor {p d : ℕ} (hp : p % 30 = 1)
    (hd : d ∣ typeIQuotient p) (hres : d % 29 ∉ badResidues) :
    NormalForm p := by
  obtain ⟨e, hde⟩ := hd
  have hnum : 29 * p + 1 = 30 * (d * e) := (typeI_exact hp).trans (congrArg (30 * ·) hde)
  have hdpos : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at hnum)
  have hepos : 0 < e := Nat.pos_of_ne_zero (by rintro rfl; simp at hnum)
  obtain ⟨i, j, a, b, hi, hj, hij, hab, hsum⟩ :=
    quotient_witness (hde ▸ typeIQuotient_mod hp) hres
  exact normalForm_of_factorPair hdpos hepos (multiplier_pos hi) (multiplier_pos hj)
    hij hab hsum (Or.inr hnum)

/-- Primality is unnecessary for the constructive direction. -/
theorem decomposition_of_typeIDivisor {p d : ℕ} (hp : p % 30 = 1)
    (hd : d ∣ typeIQuotient p) (hres : d % 29 ∉ badResidues) :
    HasSierpinskiDecomposition p := by
  have hp_pos : 0 < p := by omega
  exact (hasSierpinskiDecomposition_iff_decomposition hp_pos).mpr
    (decomposition_of_normalForm hp_pos (normalForm_of_typeIDivisor hp hd hres))

/-- The pair `(1, 86)` gives a Type II witness whenever `430 ∣ p + 29`. -/
theorem normalForm_of_typeII430 {p : ℕ} (h : 430 ∣ p + 29) : NormalForm p :=
  ⟨1, 86, 29, by decide, by decide, by decide, by decide, Or.inl h⟩

theorem normalForm_of_typeIIDivisor43 {p : ℕ} (hp : p % 30 = 1)
    (hd : 43 ∣ typeIIQuotient p) : NormalForm p := by
  apply normalForm_of_typeII430
  rw [typeII_exact hp]
  exact dvd_trans (by decide : 430 ∣ 30 * 43) (Nat.mul_dvd_mul_left 30 hd)

theorem decomposition_of_mod430 {p : ℕ} (hp : p % 430 = 401) :
    HasSierpinskiDecomposition p := by
  have hp_pos : 0 < p := by omega
  exact (hasSierpinskiDecomposition_iff_decomposition hp_pos).mpr
    (decomposition_of_normalForm hp_pos (normalForm_of_typeII430 (by omega)))

/-- Explicit denominators for the Type II witness at the example denominator. -/
theorem example_decomposition :
    Decomposition 235251638891369101 47050327778273826
      386116280937733491366357753957573 33206000160645080257506766840351278 := by
  unfold Decomposition
  decide

/-- Seven factors different from one modulo 29 in the Type I quotient suffice. -/
theorem decomposition_of_seven_factors {p : ℕ} {xs : List ℕ} (hp : p % 30 = 1)
    (hl : xs.length = 7) (hd : xs.prod ∣ typeIQuotient p)
    (hx : ∀ x ∈ xs, x % 29 ≠ 1) : HasSierpinskiDecomposition p := by
  obtain ⟨d, hd, hout⟩ :=
    SierpinskiSevenFactors.exists_dvd_not_allowed29_of_seven_factors hl hd hx
  exact decomposition_of_typeIDivisor hp hd hout

#print axioms decomposition_of_seven_factors

theorem example_hasSierpinskiDecomposition : HasSierpinskiDecomposition 235251638891369101 :=
  (hasSierpinskiDecomposition_iff_decomposition (by decide)).mpr
    ⟨_, _, _, by decide, by decide, by decide, example_decomposition⟩

#print axioms decomposition_of_typeIDivisor
#print axioms decomposition_of_mod430
#print axioms example_hasSierpinskiDecomposition

end SierpinskiOffset29
