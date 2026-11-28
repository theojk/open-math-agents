import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.NormNum.Prime

/-! A prime in the parent H2 class whose head divisors are all 1 modulo 20. -/

namespace SierpinskiPureHeadExample

def p : ℕ := 459790367401
def q : ℕ := 2242879841
def A : ℕ := 41 * q

private theorem pow_eq_binary {n : ℕ} (a : ZMod n) (k : ℕ) :
    a ^ k = npowBinRec k a := by
  induction k with
  | zero => rw [pow_zero, npowBinRec_zero]
  | succ k ih => rw [pow_succ, npowBinRec_succ, ih]

private theorem prime_dvd_list_prod {r : ℕ} (hr : r.Prime) (factors : List ℕ)
    (hf : ∀ a ∈ factors, Nat.Prime a) (hd : r ∣ factors.prod) : r ∈ factors := by
  induction factors with
  | nil => exact (hr.not_dvd_one hd).elim
  | cons a factors ih =>
    rcases hr.dvd_mul.mp (show r ∣ a * factors.prod from hd) with ha | hrest
    · have haPrime := hf a (List.mem_cons_self ..)
      exact List.mem_cons.mpr (Or.inl ((Nat.dvd_prime_two_le haPrime hr.two_le).mp ha))
    · exact List.mem_cons.mpr (Or.inr (ih (fun b hb => hf b (List.mem_cons_of_mem a hb)) hrest))

-- Check the order of the witness with binary powers throughout the certificate.
private theorem prime_of_lucas_certificate {n : ℕ} (a : ZMod n) (factors : List ℕ)
    (hprod : n - 1 = factors.prod) (hf : ∀ r ∈ factors, Nat.Prime r)
    (hpow : npowBinRec (n - 1) a = 1)
    (hproper : factors.all (fun r => decide (npowBinRec ((n - 1) / r) a ≠ 1)) = true) :
    n.Prime := by
  apply lucas_primality n a
  · rwa [pow_eq_binary]
  · intro r hr hd
    rw [pow_eq_binary]
    rw [hprod] at hd
    exact of_decide_eq_true (List.all_eq_true.mp hproper r (prime_dvd_list_prod hr factors hf hd))

theorem p_prime : p.Prime := by
  refine prime_of_lucas_certificate (19 : ZMod p)
    [2, 2, 2, 3, 3, 5, 5, 7, 13, 17, 163, 1013] (by decide) ?_ (by decide) (by decide)
  simp only [List.forall_mem_cons]
  norm_num

theorem q_prime : q.Prime := by
  refine prime_of_lucas_certificate (3 : ZMod q)
    [2, 2, 2, 2, 2, 5, 293, 47843] (by decide) ?_ (by decide) (by decide)
  simp only [List.forall_mem_cons]
  norm_num

theorem head_eq : (p + 4) / 5 = A := by decide

theorem p_mod_278460 : p % 278460 = 1 := by decide

theorem head_not_prime : ¬ A.Prime := by
  change ¬ Nat.Prime (41 * q)
  rw [Nat.prime_mul_iff]
  have hq : q ≠ 1 := by decide
  norm_num [hq]

theorem head_divisor_mod_20 {d : ℕ} (hd : d ∣ A) : d % 20 = 1 := by
  change d ∣ 41 * q at hd
  obtain ⟨a, b, ha, hb, rfl⟩ := Nat.dvd_mul.mp hd
  have h41 : Nat.Prime 41 := by norm_num
  rcases (Nat.dvd_prime h41).mp ha with rfl | rfl <;>
    rcases (Nat.dvd_prime q_prime).mp hb with rfl | rfl <;> decide

/-- The premises of the parent reduction's `H2` hold for `p`. -/
theorem parent_h2_hypotheses :
    p.Prime ∧ p % 180 = 1 ∧ 18001 < p ∧ ¬ ((p + 4) / 5).Prime ∧
      (∀ d : ℕ, d ∣ (p + 4) / 5 → d % 4 ≠ 3) := by
  rw [head_eq]
  refine ⟨p_prime, by decide, by decide, head_not_prime, fun d hd => ?_⟩
  rw [← Nat.mod_mod_of_dvd d (by decide : 4 ∣ 20), head_divisor_mod_20 hd]
  decide

#print axioms p_prime
#print axioms q_prime
#print axioms head_divisor_mod_20
#print axioms parent_h2_hypotheses

end SierpinskiPureHeadExample
