import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

namespace SierpinskiQuadraticProgression

private theorem prime_dvd_root {q : ℕ} (hq : q.Prime) {x : ℤ}
    (h : (q:ℤ) ∣ x^2) : (q:ℤ) ∣ x := by
  rw [← Int.natAbs_dvd_natAbs] at h ⊢
  simpa using hq.dvd_of_dvd_pow (by simpa using h : q ∣ x.natAbs^2)

/-- The root of a residual quadratic denominator runs through exactly the
multiples of 9282. -/
theorem root_progression (x : ℤ) :
    (5*x^2+1)%278460=1 ↔ (9282:ℤ) ∣ x := by
  constructor
  · intro h
    have hd : (55692:ℤ) ∣ x^2 := by omega
    have d (q : ℕ) (hq : q.Prime) (hdiv : (q:ℤ) ∣ 55692) : (q:ℤ) ∣ x :=
      prime_dvd_root hq (hdiv.trans hd)
    have h2 := d 2 (by decide) (by decide)
    have h3 := d 3 (by decide) (by decide)
    have h7 := d 7 (by decide) (by decide)
    have h13 := d 13 (by decide) (by decide)
    have h17 := d 17 (by decide) (by decide)
    change ((9282:ℕ):ℤ) ∣ x
    apply Int.natCast_dvd.mpr
    have h6 : 6 ∣ x.natAbs :=
      (by decide : Nat.Coprime 2 3).mul_dvd_of_dvd_of_dvd (Int.natCast_dvd.mp h2) (Int.natCast_dvd.mp h3)
    have h42 : 42 ∣ x.natAbs :=
      (by decide : Nat.Coprime 6 7).mul_dvd_of_dvd_of_dvd h6 (Int.natCast_dvd.mp h7)
    have h546 : 546 ∣ x.natAbs :=
      (by decide : Nat.Coprime 42 13).mul_dvd_of_dvd_of_dvd h42 (Int.natCast_dvd.mp h13)
    exact (by decide : Nat.Coprime 546 17).mul_dvd_of_dvd_of_dvd h546 (Int.natCast_dvd.mp h17)
  · rintro ⟨k,rfl⟩
    rw [show 5*(9282*k)^2+1=278460*(1547*k^2)+1 by ring]
    omega

/-- Every member has two explicit primitive norm representations. -/
theorem quadratic_norms (x : ℕ) :
    let p := 5*x^2+1
    x.Coprime 1 ∧ (2*x).Coprime 1 ∧ p+4=5*(x^2+1^2) ∧
      4*(x^2+1^2)=(2*x)^2+1^2+3 := by
  dsimp only
  exact ⟨Nat.coprime_one_right _,Nat.coprime_one_right _,by ring,by ring⟩

#print axioms root_progression

end SierpinskiQuadraticProgression
