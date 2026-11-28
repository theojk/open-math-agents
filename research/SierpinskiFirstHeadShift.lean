import SierpinskiHeadComplement
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.IntervalCases

namespace SierpinskiFirstHeadShift

private theorem root_iff (j : ℕ) : (2*j)^2%9=1 ↔ j%9=4 ∨ j%9=5 := by
  have hh : (2*j)^2%9=(2*(j%9))^2%9 := by
    calc
      _ = ((2*j)%9)^2%9 := Nat.pow_mod _ _ _
      _ = _ := by rw [Nat.mul_mod 2 j, show 2%9=2 by decide, ← Nat.pow_mod]
  rw [hh]
  have hlt := Nat.mod_lt j (by decide : 0<9)
  generalize j%9=z at *
  interval_cases z <;> decide

private theorem divisor_pm {N : ℕ} (hN : 0<N)
    (hpr : ∀ q : ℕ, q.Prime → q ∣ N → q%9=1 ∨ q%9=8)
    {d : ℕ} (hd : d ∣ N) : d%9=1 ∨ d%9=8 := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases ho : d=1
    · simp [ho]
    obtain ⟨q,hq,e,he⟩ := Nat.exists_prime_and_dvd ho
    have hen := (he ▸ Nat.dvd_mul_left e q).trans hd
    have hepos := Nat.pos_of_dvd_of_pos hen hN
    have hlt : e<d := by rw [he]; simpa using Nat.mul_lt_mul_of_pos_right hq.one_lt hepos
    have hqmod := hpr q hq ((he ▸ Nat.dvd_mul_right q e).trans hd)
    have hemod := ih e hlt hen
    rw [he,Nat.mul_mod]
    rcases hqmod with h|h <;> rcases hemod with e|e <;> rw [h,e] <;> decide

/-- For A+1=2N the first-shift construction misses exactly when every
prime factor of N belongs to {1,-1} modulo nine. -/
theorem miss_iff {N : ℕ} (hn : N%9=1) :
    (¬ ∃ j : ℕ, j ∣ 2*N ∧ (2*j)^2%9=1) ↔
      ∀ q : ℕ, q.Prime → q ∣ N → q%9=1 ∨ q%9=8 := by
  constructor
  · intro h q _ hq
    have hd := hq.trans (Nat.dvd_mul_left N 2)
    have htwo := Nat.mul_dvd_mul_left 2 hq
    have h1 : ¬ (q%9=4 ∨ q%9=5) := fun hh => h ⟨q,hd,(root_iff q).mpr hh⟩
    have h2 : ¬ ((2*q)%9=4 ∨ (2*q)%9=5) := fun hh => h ⟨2*q,htwo,(root_iff _).mpr hh⟩
    rw [Nat.mul_mod,show 2%9=2 by decide] at h2
    have h3 : ¬ 3 ∣ q := by
      intro hh
      have := Nat.mod_eq_zero_of_dvd (hh.trans hq)
      omega
    have h39 : q%9%3≠0 := by rw [Nat.mod_mod_of_dvd q (by decide : 3 ∣ 9)]; exact fun hz => h3 (Nat.dvd_of_mod_eq_zero hz)
    have hlt := Nat.mod_lt q (by decide : 0<9)
    generalize q%9=z at h1 h2 h39 hlt ⊢
    interval_cases z <;> omega
  · rintro h ⟨j,hj,hr⟩
    obtain ⟨u,v,hu,hv,huv⟩ := Nat.dvd_mul.mp hj
    have hpm := divisor_pm (by omega : 0<N) h hv
    have hbad := (root_iff j).mp hr
    rw [← huv,Nat.mul_mod] at hbad
    rcases (Nat.dvd_prime Nat.prime_two).mp hu with rfl | rfl <;>
      rcases hpm with h | h <;> rw [h] at hbad <;> omega

#print axioms miss_iff

end SierpinskiFirstHeadShift
