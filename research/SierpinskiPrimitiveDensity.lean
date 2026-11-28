import SierpinskiHeadFamily
import SierpinskiPrimitiveHead

namespace SierpinskiPrimitiveDensity

open SierpinskiPrimitiveHead

/-- The elementary part of applying the shifted-form prime theorem with
B=725 and shift -4. Every prime counted in the indicated progression is
in the H2 family above the finite cutoff and splits at M=(p+4)/5+5. -/
theorem family_725 {p n : ℕ} (hp : p.Prime) (hsize : 18001 < p) (hr : p % 13923 = 1)
    (he : p + 4 = 725 * n) (hn : PrimitiveSum n) :
    p % 278460 = 1 ∧ ¬ ((p+4)/5).Prime ∧ (∀ d : ℕ, d ∣ (p+4)/5 → d % 4 ≠ 3) ∧
    (let M := (p+4)/5+5
     ∃ y z : ℕ, 0 < y ∧ 0 < z ∧ 5*M*y*z = p*(M*y+M*z+y*z)) := by
  have hpodd := hp.eq_two_or_odd.resolve_left (by clear * - hsize; omega : p ≠ 2)
  have hnodd : n % 2 = 1 := by
    have hm := congrArg (fun a : ℕ => a % 2) he
    change (p+4)%2 = (725*n)%2 at hm
    rw [Nat.add_mod, Nat.mul_mod, hpodd] at hm
    simpa only [show 725 % 2 = 1 by decide, one_mul, Nat.mod_mod] using hm.symm
  have hnpos : 0 < n := by clear * - hnodd; omega
  have hprime := (primitiveSum_iff hnodd).mp hn
  have hhead : (p + 4) / 5 = 145 * n := by
    rw [he, show 725*n=5*(145*n) by ring1, Nat.mul_div_cancel_left _ (by decide)]
  have hAmod {d : ℕ} (hd : d ∣ 145*n) : d % 4 = 1 := by
    refine all_divisors_one (Nat.mul_pos (by decide) hnpos) ?_ hd
    intro q hq hprod
    rcases hq.dvd_mul.mp hprod with hf | hf
    · rcases hq.dvd_mul.mp (show q ∣ 5*29 by simpa using hf) with h5 | h29
      · rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp h5 with rfl | rfl <;> decide
      · rcases (Nat.dvd_prime (by decide : Nat.Prime 29)).mp h29 with rfl | rfl <;> decide
    · exact hprime q hq hf
  have hA4 := hAmod (dvd_refl (145*n))
  have hp20 : p % 20 = 1 := by
    have hpA : p+4 = 5*(145*n) := by rw [he]; ring
    have hm := congrArg (fun a : ℕ => a % 20) hpA
    change (p+4)%20 = (5*(145*n))%20 at hm
    rw [show 20 = 5*4 by decide, Nat.mul_mod_mul_left] at hm
    rw [hA4] at hm
    clear * - hm
    omega
  have hc : ¬ Nat.Prime (145*n) := by
    intro h
    have hd : 5 ∣ 145*n := (by decide : 5 ∣ 145).trans (Nat.dvd_mul_right _ _)
    rcases (Nat.dvd_prime h).mp hd with hf | hf
    · exact (by decide : (5:ℕ) ≠ 1) hf
    · clear * - hf hnpos; omega
  have hcrt := (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 20 13923)).mp
    (show p ≡ 1 [MOD 20] ∧ p ≡ 1 [MOD 13923] from ⟨hp20, hr⟩)
  refine ⟨hcrt, (by rw [hhead]; exact hc), ?_, ?_⟩
  · intro d hd
    rw [hhead] at hd
    rw [hAmod hd]
    decide
  · exact SierpinskiHeadFamily.fixed_head_five (by rw [hhead, he]; ring1 : p+4=5*((p+4)/5))
      (Nat.odd_iff.mpr (by rw [hhead]; clear * - hA4; omega)) (by rw [hhead]; exact Nat.dvd_mul_right 145 n)

#print axioms family_725

end SierpinskiPrimitiveDensity
