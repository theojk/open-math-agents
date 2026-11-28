import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! The complementary head construction extends from squares of divisors of
`B + 1` to arbitrary divisors of `(B + 1)²`. -/

namespace SierpinskiHeadSquareDivisor

/-- The offset condition from `SierpinskiHeadComplement.offset_iff` with a
general positive divisor in place of `j²`. -/
theorem offset_iff {t e : ℕ} (he : 0 < e) :
    5 * t + 4 ∣ 5 * t * e + 1 ↔ 5 * t + 4 ∣ 4 * e - 1 := by
  have hsub : 4 * e - 1 + 1 = 4 * e := by omega
  have hsum : (5 * t * e + 1) + (4 * e - 1) = (5 * t + 4) * e := by
    calc
      _ = 5 * t * e + (4 * e - 1 + 1) := by ac_rfl
      _ = _ := by rw [hsub]; ring
  have hd : 5 * t + 4 ∣ (5 * t * e + 1) + (4 * e - 1) :=
    hsum ▸ Nat.dvd_mul_right _ _
  exact ⟨fun h => (Nat.dvd_add_iff_right h).mpr hd,
    fun h => (Nat.dvd_add_iff_left h).mpr hd⟩

theorem normalized_divisor {t V e : ℕ} (hV : 0 < V) (he : e ∣ V ^ 2)
    (hoffset : 5 * t + 4 ∣ 4 * e - 1) :
    t * e ∣ (t * V) ^ 2 ∧ 5 * t + 4 ∣ 5 * (t * e) + 1 := by
  have hepos : 0 < e := Nat.pos_of_ne_zero (by
    rintro rfl
    exact (ne_of_gt (pow_pos hV 2)) (Nat.zero_dvd.mp he))
  obtain ⟨q, hq⟩ := he
  refine ⟨⟨t * q, ?_⟩, ?_⟩
  · rw [Nat.mul_pow, hq]
    ring
  · simpa only [mul_assoc] using (offset_iff hepos).mpr hoffset

private theorem five_pivot {p t B : ℕ} (hA : p + 4 = 5 * t * B) :
    5 * (t * (B + 1)) = p + (5 * t + 4) := by
  rw [← mul_assoc, Nat.mul_add_one, ← hA]
  omega

private theorem offset_coprime_five_pivot {p t B : ℕ} (hp : p.Prime)
    (hpk : 5 * t + 4 < p) (hA : p + 4 = 5 * t * B) :
    (5 * t + 4).Coprime (5 * (t * (B + 1))) := by
  have hnd : ¬ p ∣ 5 * t + 4 := fun h =>
    (Nat.not_le_of_gt hpk) (Nat.le_of_dvd (by omega) h)
  rw [five_pivot hA, Nat.coprime_add_self_right]
  exact (hp.coprime_iff_not_dvd.mpr hnd).symm

theorem offset_coprime {p t B : ℕ} (hp : p.Prime) (hpk : 5 * t + 4 < p)
    (hA : p + 4 = 5 * t * B) : (5 * t + 4).Coprime (B + 1) :=
  (offset_coprime_five_pivot hp hpk hA).coprime_dvd_right
    (dvd_trans (Nat.dvd_mul_left (B + 1) t) (Nat.dvd_mul_left _ 5))

/-- At `M = t(B + 1)`, the complementary divisor of `d = t e` gives the
two remaining denominators. Only `z` is divisible by `p`. -/
theorem split {p t B e : ℕ} (hp : p.Prime) (hpk : 5 * t + 4 < p)
    (hA : p + 4 = 5 * t * B) (he : e ∣ (B + 1) ^ 2)
    (hoffset : 5 * t + 4 ∣ 4 * e - 1) :
    let k := 5 * t + 4
    let M := t * (B + 1)
    let d := t * e
    let c := M ^ 2 / d
    let y := (p * M + c) / k
    let z := p * ((M + p * d) / k)
    0 < M ∧ 0 < y ∧ 0 < z ∧ ¬ p ∣ M ∧ ¬ p ∣ y ∧ p ∣ z ∧
      5 * M * y * z = p * (M * y + M * z + y * z) := by
  intro k M d c y z
  let w := (M + p * d) / k
  have hk : 0 < k := by dsimp [k]; omega
  have hM5 : 5 * M = p + k := five_pivot hA
  have hM : 0 < M := by have := hp.pos; omega
  have hpM : ¬ p ∣ M := fun h => (Nat.not_le_of_gt (by omega)) (Nat.le_of_dvd hM h)
  have hcopM : k.Coprime M :=
    (offset_coprime_five_pivot hp hpk hA).coprime_dvd_right (Nat.dvd_mul_left M 5)
  obtain ⟨hd, hde⟩ := normalized_divisor (Nat.succ_pos B) he hoffset
  have hc : d * c = M ^ 2 := Nat.mul_div_cancel' hd
  have hydiv : k ∣ p * M + c := by
    apply (Nat.dvd_add_iff_left (Nat.dvd_mul_right k M)).mpr
    have hsum : (p * M + c) + k * M = c * (5 * d + 1) := by
      calc
        _ = (p + k) * M + c := by ring
        _ = 5 * M ^ 2 + c := by rw [← hM5]; ring
        _ = _ := by rw [← hc]; ring
    rw [hsum]
    exact Nat.dvd_mul_left_of_dvd hde c
  have hwdiv : k ∣ M + p * d := by
    apply hcopM.dvd_of_dvd_mul_left
    have hsum : M * (M + p * d) = d * (p * M + c) := by
      calc
        _ = M ^ 2 + p * M * d := by ring
        _ = _ := by rw [← hc]; ring
    rw [hsum]
    exact Nat.dvd_mul_left_of_dvd hydiv d
  have hy : k * y = p * M + c := Nat.mul_div_cancel' hydiv
  have hw : k * w = M + p * d := Nat.mul_div_cancel' hwdiv
  have hypos : 0 < y := Nat.pos_of_ne_zero (by
    intro hz
    rw [hz, mul_zero] at hy
    exact (ne_of_gt (Nat.add_pos_left (Nat.mul_pos hp.pos hM) c)) hy.symm)
  have hwpos : 0 < w := Nat.pos_of_ne_zero (by
    intro hz
    rw [hz, mul_zero] at hw
    omega)
  have hpy : ¬ p ∣ y := by
    intro h
    have hpc : p ∣ c := by
      apply (Nat.dvd_add_iff_right (Nat.dvd_mul_right p M)).mpr
      rw [← hy]
      exact Nat.dvd_mul_left_of_dvd h k
    exact hpM (hp.dvd_of_dvd_pow (hc ▸ Nat.dvd_mul_left_of_dvd hpc d))
  have hcw : c * w = M * y := by
    apply Nat.eq_of_mul_eq_mul_left hk
    calc
      _ = c * (k * w) := by ring
      _ = c * M + p * (d * c) := by rw [hw]; ring
      _ = M * (p * M + c) := by rw [hc]; ring
      _ = _ := by rw [← hy]; ring
  have htwo : k * y * w = M * (y + p * w) := by
    calc
      _ = p * M * w + c * w := by rw [hy, Nat.add_mul]
      _ = _ := by rw [hcw]; ring
  refine ⟨hM, hypos, Nat.mul_pos hp.pos hwpos, hpM, hpy, Nat.dvd_mul_right p w, ?_⟩
  change 5 * M * y * (p * w) = p * (M * y + M * (p * w) + y * (p * w))
  calc
    _ = (p + k) * y * (p * w) := by rw [hM5]
    _ = p * (k * y * w + y * (p * w)) := by ring
    _ = _ := by rw [htwo]; ring

theorem example_prime : Nat.Prime 14479921 := by norm_num1

theorem example_nonsquare : ¬ IsSquare (93924 : ℕ) := by
  rintro ⟨j, hj⟩
  exact Nat.not_exists_sq (m := 306) (by decide) (by decide) ⟨j, hj.symm⟩

/-- None of the divisors of `579198 = 2 · 3 · 37 · 2609` satisfies the root
condition from `SierpinskiHeadComplement.split` modulo 29. -/
theorem example_no_root_divisor {j : ℕ} (hj : j ∣ 579198) : (2 * j) ^ 2 % 29 ≠ 1 := by
  obtain ⟨a, u, ha, hu, rfl⟩ := Nat.dvd_mul.mp (show j ∣ 2 * (3 * (37 * 2609)) from hj)
  obtain ⟨b, v, hb, hv, rfl⟩ := Nat.dvd_mul.mp hu
  obtain ⟨c, d, hc, hd, rfl⟩ := Nat.dvd_mul.mp hv
  rcases (Nat.dvd_prime Nat.prime_two).mp ha with rfl | rfl <;>
    rcases (Nat.dvd_prime Nat.prime_three).mp hb with rfl | rfl <;>
    rcases (Nat.dvd_prime (by norm_num1 : Nat.Prime 37)).mp hc with rfl | rfl <;>
    rcases (Nat.dvd_prime (by norm_num1 : Nat.Prime 2609)).mp hd with rfl | rfl <;>
    decide

/-- The square-divisor witness is `93924`, with `t = 5` and `B + 1 = 579198`. -/
theorem example_split :
    let p : ℕ := 14479921
    let M : ℕ := 2895990
    let y : ℕ := 1445990492255
    let z : ℕ := 3395323474800569490
    0 < M ∧ 0 < y ∧ 0 < z ∧ ¬ p ∣ M ∧ ¬ p ∣ y ∧ p ∣ z ∧
      5 * M * y * z = p * (M * y + M * z + y * z) :=
  split (t := 5) (B := 579197) (e := 93924)
    example_prime (by decide) (by decide) (by decide) (by decide)

#print axioms split
#print axioms example_nonsquare
#print axioms example_no_root_divisor
#print axioms example_split

end SierpinskiHeadSquareDivisor
