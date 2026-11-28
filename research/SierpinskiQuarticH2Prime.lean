import SierpinskiFourNine
import SierpinskiNormPropagation
import SierpinskiPrimitiveHead
import SierpinskiPureHeadExample

/-! The cc1 prime in agy's quartic progression, with its original H2 head
and an explicit decomposition from norm propagation. -/

namespace SierpinskiQuarticH2Prime

def w : ℤ := 13
def z : ℤ := 120612
def x : ℕ := 219227257324530
def beta : ℤ := 219227075562267
def gamma : ℤ := 109613719543472
def p : ℕ := 240302951770178462668698604501

theorem z_eq : z = -54 + 9282 * w := by decide
theorem x_eq : SierpinskiNormPropagation.x z = (x : ℤ) := by decide
theorem beta_eq : SierpinskiNormPropagation.beta z = beta := by decide
theorem gamma_eq : SierpinskiNormPropagation.gamma z = gamma := by decide
theorem p_eq : SierpinskiNormPropagation.p z = (p : ℤ) := by decide
theorem p_eq_square : p = 5 * x ^ 2 + 1 := by decide

theorem p_sub_one :
    p - 1 = 2 ^ 2 * 3 ^ 4 * 5 ^ 3 * 7 ^ 2 * 13 ^ 2 * 17 ^ 2 * 14051 ^ 2 * 112061 ^ 2 := by
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem p_prime : p.Prime := by
  refine SierpinskiPureHeadExample.prime_of_lucas_certificate (10 : ZMod p)
    [2, 2, 3, 3, 3, 3, 5, 5, 5, 7, 7, 13, 13, 17, 17, 14051, 14051, 112061, 112061]
    (by decide) ?_ (by decide) (by decide)
  simp only [List.forall_mem_cons]
  norm_num

theorem p_mod_278460 : p % 278460 = 1 := by
  have h := SierpinskiNormPropagation.progression w
  rw [← z_eq, p_eq] at h
  exact_mod_cast h

theorem head_eq : (p + 4) / 5 = x ^ 2 + 1 := by decide

theorem dvd_head : 29 ∣ x ^ 2 + 1 := by decide

theorem head_not_prime : ¬ ((p + 4) / 5).Prime := by
  intro hp
  have hdiv : 29 ∣ (p + 4) / 5 := by simpa only [head_eq] using dvd_head
  have hd := (Nat.dvd_prime hp).mp hdiv
  exact hd.elim (by decide) (by decide)

theorem head_no_divisor_three_mod_four {d : ℕ} (hd : d ∣ (p + 4) / 5) : d % 4 ≠ 3 := by
  apply (SierpinskiPrimitiveHead.primitiveSum_iff_divisors (by decide)).mp
    ⟨x, 1, by simp, head_eq⟩ d hd

theorem parent_h2_hypotheses :
    p.Prime ∧ p % 180 = 1 ∧ 18001 < p ∧ ¬ ((p + 4) / 5).Prime ∧
      (∀ d : ℕ, d ∣ (p + 4) / 5 → d % 4 ≠ 3) :=
  ⟨p_prime, by decide, by decide, head_not_prime, fun _ => head_no_divisor_three_mod_four⟩

/-- Both Type II and Type I fail the offset-four witness criterion. -/
theorem offset_four_failures :
    (¬ ∃ r s : ℕ, 0 < r ∧ 0 < s ∧ 5 * r * s ∣ p + 4 ∧ 4 ∣ r + s) ∧
    (¬ ∃ r s : ℕ, 0 < r ∧ 0 < s ∧ 5 * r * s ∣ 4 * p + 1 ∧ 4 ∣ r + s) := by
  rw [SierpinskiFourNine.typeII_four_iff p_mod_278460,
    SierpinskiFourNine.typeI_four_iff p_mod_278460]
  have typeI_no_divisor_three : ∀ d : ℕ, d ∣ (4 * p + 1) / 5 → d % 4 ≠ 3 :=
    (SierpinskiPrimitiveHead.primitiveSum_iff_divisors (by decide)).mp
      ⟨2 * x, 1, by simp, by decide⟩
  constructor
  · rintro ⟨d, _, hd, hmod⟩
    have hthree := head_no_divisor_three_mod_four hd
    have hodd := SierpinskiWeightTwo.divisor_odd (by decide : ((p + 4) / 5) % 2 = 1) hd
    omega
  · rintro ⟨d, _, hd, hmod⟩
    have hthree := typeI_no_divisor_three d hd
    have hodd := SierpinskiWeightTwo.divisor_odd (by decide : ((4 * p + 1) / 5) % 2 = 1) hd
    omega

def C : ℤ := 48060590354035758301898742048
def D : ℤ := 105361826731113432763636845581354445663927534
def E : ℤ := 52681000721609640782522296785895434408734944

theorem decomposition_cleared :
    0 < C ∧ 0 < D ∧ 0 < E ∧ 5 * C * D * E = (p : ℤ) * (D * E + C * E + C * D) := by
  have h := SierpinskiNormPropagation.cleared_triple z
  dsimp only at h
  rwa [p_eq, beta_eq, gamma_eq,
    show 2 * beta * gamma = C by decide,
    show 2 * (p : ℤ) * beta = D by decide,
    show 2 * (p : ℤ) * gamma = E by decide] at h

theorem decomposition :
    (5 : ℚ) / p = 1 / (C : ℚ) + 1 / (D : ℚ) + 1 / (E : ℚ) := by
  obtain ⟨hC, hD, hE, h⟩ := decomposition_cleared
  have hp : (p : ℚ) ≠ 0 := by exact_mod_cast p_prime.ne_zero
  have hC' : (C : ℚ) ≠ 0 := by exact_mod_cast hC.ne'
  have hD' : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  have hE' : (E : ℚ) ≠ 0 := by exact_mod_cast hE.ne'
  have h' : 5 * (C : ℚ) * D * E = (p : ℚ) * (D * (E : ℚ) + C * (E : ℚ) + C * (D : ℚ)) := by
    exact_mod_cast h
  field_simp [hp, hC', hD', hE']
  linear_combination h'

#print axioms p_prime
#print axioms parent_h2_hypotheses
#print axioms offset_four_failures
#print axioms decomposition

end SierpinskiQuarticH2Prime
