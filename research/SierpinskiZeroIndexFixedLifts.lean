import SierpinskiPrimeNormalForm
import SierpinskiSquarePellArithmetic
import SierpinskiZeroIndexPeriodCertificates

/-! Two residue classes in the zero-index family have a fixed factor at head `5`. -/

namespace SierpinskiZeroIndexFixedLifts

open SierpinskiEgyptianFractionConjecture (HasSierpinskiDecomposition)

/-- Moving `p₀` by a multiple of `5 * H * U` preserves the fixed factor `U`
and both divisibilities. -/
theorem fixed_factor_pair {p₀ H U V : ℕ}
    (hprod : U * V = p₀ ^ 2 + 5 * H ^ 2)
    (hU : 5 * H ∣ p₀ + U) (hV : 5 * H ∣ p₀ + V) (n : ℕ) :
    let p := p₀ + 5 * H * U * n
    let W := V + 10 * H * p₀ * n + 25 * H ^ 2 * U * n ^ 2
    U * W = p ^ 2 + 5 * H ^ 2 ∧ 5 * H ∣ p + U ∧ 5 * H ∣ p + W := by
  dsimp
  obtain ⟨a, ha⟩ := hU
  obtain ⟨b, hb⟩ := hV
  refine ⟨?_, ⟨a + U * n, ?_⟩, ⟨b + U * n + 2 * p₀ * n + 5 * H * U * n ^ 2, ?_⟩⟩
  · calc
      _ = U * V + U * (10 * H * p₀ * n + 25 * H ^ 2 * U * n ^ 2) := by ring
      _ = _ := by rw [hprod]; ring
  · calc
      _ = (p₀ + U) + 5 * H * U * n := by ring
      _ = _ := by rw [ha]; ring
  · calc
      _ = (p₀ + V) + 5 * H * U * n + 10 * H * p₀ * n + 25 * H ^ 2 * U * n ^ 2 := by ring
      _ = _ := by rw [hb]; ring

/-- A positive initial denominator and head give decompositions along the lift.
The factor-pair denominator formula and the rational bridge are the existing
results from `SierpinskiSquarePellArithmetic` and `SierpinskiPrimeNormalForm`. -/
theorem decomposition_of_fixed_factor_pair {p₀ H U V : ℕ}
    (hp₀ : 0 < p₀) (hH : 0 < H) (hprod : U * V = p₀ ^ 2 + 5 * H ^ 2)
    (hU : 5 * H ∣ p₀ + U) (hV : 5 * H ∣ p₀ + V) (n : ℕ) :
    HasSierpinskiDecomposition (p₀ + 5 * H * U * n) := by
  have hp : 0 < p₀ + 5 * H * U * n := Nat.add_pos_left hp₀ _
  obtain ⟨hprod', hU', hW⟩ := fixed_factor_pair hprod hU hV n
  apply (SierpinskiPrimeNormalForm.hasSierpinskiDecomposition_iff_decomposition hp).mpr
  exact ⟨_, _, _, SierpinskiSquareCofactor.denominators_of_factor_pair hp hH hprod' hU' hW⟩

/-- The coefficient of the zero-index parameter. -/
def stride : ℕ := 278460 * 1863037453200

/-- The class `39` modulo `41` uses the fixed factor `574`. -/
theorem decomposition_class_39_mod_41 (n : ℕ) :
    HasSierpinskiDecomposition (1 + stride * (39 + 41 * n)) := by
  rw [show 1 + stride * (39 + 41 * n) =
    (1 + stride * 39) + 5 * 5 * 574 * (1482232597765920 * n) by unfold stride; ring]
  exact decomposition_of_fixed_factor_pair (H := 5) (U := 574)
    (V := 713158611475590735470253527937062049)
    (by decide) (by decide) (by decide) (by decide) (by decide) _

/-- The class `501` modulo `1087` uses the fixed factor `2174`. -/
theorem decomposition_class_501_mod_1087 (n : ℕ) :
    HasSierpinskiDecomposition (1 + stride * (501 + 1087 * n)) := by
  rw [show 1 + stride * (501 + 1087 * n) =
    (1 + stride * 501) + 5 * 5 * 2174 * (10375628184361440 * n) by unfold stride; ring]
  exact decomposition_of_fixed_factor_pair (H := 5) (U := 2174)
    (V := 31073109899849590130040024892648432449)
    (by decide) (by decide) (by decide) (by decide) (by decide) _

/-- The 11-of-12 seed is the term at `n = 650639` in the second class. -/
theorem decomposition_seed_707245094 :
    HasSierpinskiDecomposition (1 + stride * 707245094) := by
  rw [show (707245094 : ℕ) = 501 + 1087 * 650639 by decide]
  exact decomposition_class_501_mod_1087 650639

/-- All 324 certified classes give official three-unit-fraction decompositions. -/
theorem decomposition_of_listed_class (c : SierpinskiZeroIndexPeriodCertificates.Row)
    (hc : c ∈ SierpinskiZeroIndexPeriodCertificates.rows) (n : ℕ) :
    HasSierpinskiDecomposition (1 + stride * (c.residue + c.period * n)) :=
  SierpinskiZeroIndexPeriodCertificates.for_each_class
    (D := HasSierpinskiDecomposition) (fun hp hH hprod hU hV n => decomposition_of_fixed_factor_pair hp hH hprod hU hV n) c hc n

#print axioms decomposition_of_listed_class

#print axioms fixed_factor_pair
#print axioms decomposition_of_fixed_factor_pair
#print axioms decomposition_class_39_mod_41
#print axioms decomposition_class_501_mod_1087
#print axioms decomposition_seed_707245094

end SierpinskiZeroIndexFixedLifts
