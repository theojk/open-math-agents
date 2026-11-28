import SierpinskiFixedDenominator
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic

namespace SierpinskiCofactorFive29

/-- The finite test uses c*R^i with c dividing 30² and i zero, one or two.
The equivalence characterizes this finite test, allowing other divisors of R. -/
private theorem table : ∀ x : Fin 29,
    let q := (6*x.val+28)%29
    q≠0 → q≠28 →
    ((q≠5 ∧ q≠6 ∧ q≠9) ↔ ∃ c : Fin 901, ∃ i : Fin 3, c.val ∣ 900 ∧
      ((30*x.val+c.val*x.val^i.val)%29=0 ∨ (5*(c.val*x.val^i.val)+1)%29=0)) := by
  decide +kernel

/-- At the fixed denominator 5*(Q+1), the two targets cover 24 of the
27 available Q-classes on the cofactor-five progression. -/
theorem split {p Q R : ℕ} (hp : p.Prime) (hp29 : p≠29)
    (he : p+4=25*Q) (hQ : Q+1=6*R)
    (h0 : Q%29≠0) (h28 : Q%29≠28)
    (h5 : Q%29≠5) (h6 : Q%29≠6) (h9 : Q%29≠9) :
    let M := 5*(Q+1)
    ∃ y z : ℕ, 0<y ∧ 0<z ∧ 5*M*y*z=p*(M*y+M*z+y*z) := by
  let x : Fin 29 := ⟨R%29,Nat.mod_lt _ (by decide)⟩
  have hqr : (6*x.val+28)%29=Q%29 := by dsimp [x]; omega
  have ht := table x
  simp only [hqr] at ht
  obtain ⟨c,i,hc,hm⟩ := (ht h0 h28).mp ⟨h5,h6,h9⟩
  let M := 5*(Q+1)
  have hM : M=30*R := by dsimp [M]; omega
  have hb : 5*M=p+29 := by dsimp [M]; omega
  have hcop : (29:ℕ).Coprime p := (Nat.coprime_primes (by decide) hp).mpr (Ne.symm hp29)
  have hprime : Nat.Prime 29 := by decide
  have hcM : (29:ℕ).Coprime M := hprime.coprime_iff_not_dvd.mpr (by
    intro h
    have hh := h.trans (Nat.dvd_mul_left M 5)
    rw [hb] at hh
    exact (hprime.coprime_iff_not_dvd.mp hcop) ((Nat.dvd_add_iff_left (dvd_refl 29)).mpr hh))
  apply (SierpinskiFixedDenominator.fixed_denominator_iff_offsets hp (by decide : 0<29)
    (by dsimp [M]; omega) hcop hcM hb).mpr
  have hri : R^i.val ∣ R^2 := pow_dvd_pow R (by have := i.isLt; omega)
  refine ⟨c.val*R^i.val,?_,?_⟩
  · rw [hM,Nat.mul_pow]
    exact Nat.mul_dvd_mul hc hri
  · have hrx : R ≡ x.val [MOD 29] := by simp [x,Nat.ModEq]
    have hd := (hrx.pow i.val).mul_left c.val
    rcases hm with hh | hh
    · left
      rw [hM]
      exact Nat.modEq_zero_iff_dvd.mp (((hrx.mul_left 30).add hd).trans hh)
    · right
      exact Nat.modEq_zero_iff_dvd.mp (((hd.mul_left 5).add_right 1).trans hh)

#print axioms split

end SierpinskiCofactorFive29
