import SierpinskiNormParameter
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic

namespace SierpinskiNormConic

/-- The smaller-parameter identity supplies a third primitive vector. -/
theorem primitive_shift {p : ℕ} {A t e : ℤ} (hp : p.Prime) (hA : 1 < A)
    (hpt : (p:ℤ)+4=5*A) (ht : 0<t) (hlt : t<A)
    (hn : A*(4*t-3)=t^2+e^2) :
    (t-2).natAbs.Coprime e.natAbs ∧ (t-2)^2+e^2=1+(4*t-3)*(A-1) := by
  have hcon : (4*t-3)*(p:ℤ)=5*e^2+(t-2)*(5*t-6) := by
    linear_combination (4*t-3)*hpt + 5*hn
  refine ⟨?_, by linear_combination -hn⟩
  by_contra hf
  obtain ⟨q,hq,hs,he⟩ := Nat.Prime.not_coprime_iff_dvd.mp hf
  have hs' := Int.natCast_dvd.mpr hs
  have he' := Int.natCast_dvd.mpr he
  have hd : (q:ℤ) ∣ 5*(p:ℤ) := by
    have h : 5*(p:ℤ)=5*e*e+(t-2)*(5*t-6-4*p) := by linear_combination hcon
    rw [h]
    exact dvd_add (dvd_mul_of_dvd_right he' _) (dvd_mul_of_dvd_left hs' _)
  have hd' : q ∣ 5*p := by exact_mod_cast hd
  rcases hq.dvd_mul.mp hd' with h5 | hqp
  · obtain rfl := ((Nat.dvd_prime (by decide : Nat.Prime 5)).mp h5).resolve_left hq.ne_one
    obtain ⟨k,hk⟩ := hs'
    obtain ⟨m,hm⟩ := he'
    have htk : t=5*k+2 := by omega
    rw [htk,hm] at hn
    have hbad : (5:ℤ) ∣ 4 := ⟨A*(4*k+1)-5*k^2-4*k-5*m^2, by push_cast at hn; linear_combination -hn⟩
    exact (by decide : ¬ (5:ℤ) ∣ 4) hbad
  · obtain rfl := ((Nat.dvd_prime hp).mp hqp).resolve_left hq.ne_one
    have hpz : 0 < (q:ℤ) := by exact_mod_cast hp.pos
    obtain ⟨k,hk⟩ := hs'
    have hk0 : k=0 := by
      by_contra! hk0
      rcases lt_or_gt_of_ne hk0 with h | h
      · have h1 := mul_le_mul_of_nonneg_left (show k ≤ -1 by omega) hpz.le
        simp only [mul_neg_one] at h1
        omega
      · have h1 := mul_le_mul_of_nonneg_left (show 1 ≤ k by omega) hpz.le
        simp only [mul_one] at h1
        omega
    rw [hk0, mul_zero] at hk
    have ht2 : t=2 := by omega
    rw [ht2] at hcon
    have heq := SierpinskiNormParameter.parameter_two hcon
    have heN : q=e.natAbs^2 := by simpa using congrArg Int.natAbs heq
    have hbig : q^2 ∣ q := calc
      q^2 ∣ e.natAbs^2 := pow_dvd_pow_of_dvd he 2
      _ = q := heN.symm
    have hle := Nat.le_of_dvd hp.pos hbig
    nlinarith [hp.two_le]

/-- Sorting the coordinates of a natural sum of two squares preserves the norm. -/
private theorem order_norm {A x y : ℕ} (h : A=x^2+y^2) :
    ∃ a b : ℤ, 0 ≤ b ∧ b ≤ a ∧ (A:ℤ)=a^2+b^2 := by
  rcases le_total y x with hxy | hyx
  · exact ⟨x,y,by positivity,by exact_mod_cast hxy,by exact_mod_cast h⟩
  · exact ⟨y,x,by positivity,by exact_mod_cast hyx,by exact_mod_cast (h.trans (add_comm _ _))⟩

/-- Every pair of norms in the residual reduction yields the bounded conic
equation and coprime shifted coordinates. -/
theorem of_two_norms {p A B x y u v : ℕ} (hp : p.Prime) (hA : 1<A)
    (hpA : p+4=5*A) (hAB : 4*A=B+3) (hX : A=x^2+y^2) (hU : B=u^2+v^2) :
    ∃ t e : ℤ, 0<t ∧ t<A ∧ (t-2).natAbs.Coprime e.natAbs ∧
      (A:ℤ)*(4*t-3)=t^2+e^2 ∧ (4*t-3)*(p:ℤ)=5*e^2+(t-2)*(5*t-6) ∧
      (t-2)^2+e^2=1+(4*t-3)*(A-1) := by
  obtain ⟨a,b,hb,hba,hx⟩ := order_norm hX
  obtain ⟨c,d,hd,hdc,hu⟩ := order_norm hU
  have ha' : 1<(A:ℤ) := by exact_mod_cast hA
  have hp' : (p:ℤ)+4=5*A := by exact_mod_cast hpA
  have hAB' : 4*(A:ℤ)=(B:ℤ)+3 := by exact_mod_cast hAB
  obtain ⟨ht,hlt,hn,he,_⟩ := SierpinskiNormParameter.smaller_parameter ha' hb hba hd hdc hx
    (show 4*(A:ℤ)-3=c^2+d^2 by linarith only [hAB',hu]) hp'
  obtain ⟨hc,hs⟩ := primitive_shift hp ha' hp' ht hlt hn
  exact ⟨_,_,ht,hlt,hc,hn,he,hs⟩

#print axioms of_two_norms

end SierpinskiNormConic
