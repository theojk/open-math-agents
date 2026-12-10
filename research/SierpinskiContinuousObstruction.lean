module

public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Lattice
import Mathlib.Tactic.Linarith

public section

/-! A continuous real solution of the cleared Sierpiński equation with positive
denominators at the right endpoint cannot have integer denominators at 1. -/

namespace SierpinskiContinuousObstruction

private theorem min_lower_bound {f a b c : ℝ}
    (hf : 0 < f) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : 5 * a * b * c = f * (a * b + a * c + b * c)) :
    f / 5 ≤ min a (min b c) := by
  have hab := mul_nonneg hf.le (mul_nonneg ha.le hb.le)
  have hac := mul_nonneg hf.le (mul_nonneg ha.le hc.le)
  have hbc := mul_nonneg hf.le (mul_nonneg hb.le hc.le)
  have ha' : f ≤ 5 * a := by
    apply (mul_le_mul_iff_right₀ (mul_pos hb hc)).mp
    nlinarith only [h, hab, hac]
  have hb' : f ≤ 5 * b := by
    apply (mul_le_mul_iff_right₀ (mul_pos ha hc)).mp
    nlinarith only [h, hab, hbc]
  have hc' : f ≤ 5 * c := by
    apply (mul_le_mul_iff_right₀ (mul_pos ha hb)).mp
    nlinarith only [h, hac, hbc]
  exact le_min (by linarith only [ha']) (le_min (by linarith only [hb']) (by linarith only [hc']))

/-- Positivity of the three denominators propagates from the right endpoint to 1. -/
theorem positive_at_one {b : ℝ} {F A B C : ℝ → ℝ} (hb : 1 ≤ b)
    (hF : ContinuousOn F (Set.Icc 1 b)) (hA : ContinuousOn A (Set.Icc 1 b))
    (hB : ContinuousOn B (Set.Icc 1 b)) (hC : ContinuousOn C (Set.Icc 1 b))
    (hFpos : ∀ x ∈ Set.Icc 1 b, 0 < F x)
    (hEq : ∀ x ∈ Set.Icc 1 b, 5 * A x * B x * C x =
      F x * (A x * B x + A x * C x + B x * C x))
    (hAb : 0 < A b) (hBb : 0 < B b) (hCb : 0 < C b) :
    0 < A 1 ∧ 0 < B 1 ∧ 0 < C 1 := by
  let barrier (x : ℝ) := min (A x) (min (B x) (C x)) - F x / 10
  have hcont : ContinuousOn barrier (Set.Icc 1 b) :=
    (hA.inf (hB.inf hC)).sub (hF.div_const 10)
  have hbmem : b ∈ Set.Icc (1 : ℝ) b := ⟨hb, le_rfl⟩
  have hright : 0 < barrier b := by
    have hbound := min_lower_bound (hFpos b hbmem) hAb hBb hCb (hEq b hbmem)
    dsimp [barrier]
    linarith only [hbound, hFpos b hbmem]
  have hleft : 0 < barrier 1 := by
    by_contra hnonpos
    obtain ⟨x, hx, hzero⟩ :=
      intermediate_value_Icc hb hcont (show 0 ∈ Set.Icc (barrier 1) (barrier b) from
        ⟨le_of_not_gt hnonpos, hright.le⟩)
    -- At a zero of the barrier, the minimum is F x / 10, which is positive.
    dsimp [barrier] at hzero
    have hmin : 0 < min (A x) (min (B x) (C x)) := by
      linarith only [hzero, hFpos x hx]
    obtain ⟨ha, hbc⟩ := lt_min_iff.mp hmin
    obtain ⟨hb', hc⟩ := lt_min_iff.mp hbc
    have hbound := min_lower_bound (hFpos x hx) ha hb' hc (hEq x hx)
    linarith only [hbound, hzero, hFpos x hx]
  have hmin : 0 < min (A 1) (min (B 1) (C 1)) := by
    dsimp [barrier] at hleft
    linarith only [hleft, hFpos 1 ⟨le_rfl, hb⟩]
  exact ⟨(lt_min_iff.mp hmin).1, lt_min_iff.mp (lt_min_iff.mp hmin).2⟩

/-- If the scale is 1 at the left endpoint, the three endpoint values
cannot simultaneously be integer casts. -/
theorem not_all_int_at_one {b : ℝ} {F A B C : ℝ → ℝ} (hb : 1 ≤ b)
    (hF : ContinuousOn F (Set.Icc 1 b)) (hA : ContinuousOn A (Set.Icc 1 b))
    (hB : ContinuousOn B (Set.Icc 1 b)) (hC : ContinuousOn C (Set.Icc 1 b))
    (hFpos : ∀ x ∈ Set.Icc 1 b, 0 < F x) (hFone : F 1 = 1)
    (hEq : ∀ x ∈ Set.Icc 1 b, 5 * A x * B x * C x =
      F x * (A x * B x + A x * C x + B x * C x))
    (hAb : 0 < A b) (hBb : 0 < B b) (hCb : 0 < C b) :
    ¬ ∃ za zb zc : ℤ, A 1 = (za : ℝ) ∧ B 1 = (zb : ℝ) ∧ C 1 = (zc : ℝ) := by
  obtain ⟨hApos, hBpos, hCpos⟩ := positive_at_one hb hF hA hB hC hFpos hEq hAb hBb hCb
  rintro ⟨za, zb, zc, ha, hb', hc⟩
  have one_le {x : ℝ} {z : ℤ} (hx : 0 < x) (hz : x = (z : ℝ)) : 1 ≤ x := by
    rw [hz] at hx ⊢
    have hzpos : 0 < z := by exact_mod_cast hx
    exact_mod_cast (show (1 : ℤ) ≤ z from Int.add_one_le_iff.mpr hzpos)
  have hAB := mul_le_mul_of_nonneg_left (one_le hCpos hc) (mul_pos hApos hBpos).le
  have hAC := mul_le_mul_of_nonneg_left (one_le hBpos hb') (mul_pos hApos hCpos).le
  have hBC := mul_le_mul_of_nonneg_left (one_le hApos ha) (mul_pos hBpos hCpos).le
  have hABC := mul_pos (mul_pos hApos hBpos) hCpos
  have hEqOne := hEq 1 ⟨le_rfl, hb⟩
  rw [hFone, one_mul] at hEqOne
  nlinarith only [hAB, hAC, hBC, hABC, hEqOne]

end SierpinskiContinuousObstruction
