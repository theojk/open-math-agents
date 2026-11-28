import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

/-! A head prime q with complementary factor B at most 4q cannot divide
the Type II first denominator on the residual class p=1 modulo 13. -/

namespace SierpinskiBalancedHead

private theorem no_lines {q B : ℕ} (hr : (q*B)%13=1)
    (hl : 4*B=15*q+13 ∨ 4*B=15*q+53) : False := by
  have table : ∀ x : Fin 13, (x.val*(15*x.val+13))%13≠4 ∧
      (x.val*(15*x.val+53))%13≠4 := by decide
  have H := table ⟨q%13,Nat.mod_lt _ (by decide)⟩
  have hq : q ≡ q%13 [MOD 13] := by simp [Nat.ModEq]
  have hval : (q*(4*B))%13=4 := by rw [show q*(4*B)=4*(q*B) by ring,Nat.mul_mod,hr]
  rcases hl with he|he
  · have hh := hq.mul ((hq.mul_left 15).add_right 13)
    exact H.1 ((show (q*(15*q+13))%13= _ from hh).symm.trans (he ▸ hval))
  · have hh := hq.mul ((hq.mul_left 15).add_right 53)
    exact H.2 ((show (q*(15*q+53))%13= _ from hh).symm.trans (he ▸ hval))

private theorem prime_in_ratio {q B w U s t h : ℕ}
    (hq : 0<q) (hq4 : q%4=1) (hB : B≤4*q) (h13 : (q*B)%13=1)
    (hA : ∀ d : ℕ, d ∣ B → d%4=1)
    (hw : 0<w) (hU : 0<U) (hs : 0<s) (ht : 0<t) (hh : 0<h)
    (he : w*U*s=B+t) (hbal : q*U+s=q*(5*t*h)+4*h) : False := by
  rcases lt_trichotomy U (5*t*h) with hneg | hzero | hpos
  · let e := 5*t*h-U
    have hep : 0<e := by dsimp [e]; omega
    have hUe : U+e=5*t*h := by dsimp [e]; omega
    have hseq : s=q*e+4*h := by rw [← hUe,Nat.mul_add] at hbal; omega
    have hprod : 4*t≤U*e := by
      obtain ⟨u,hu⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hU)
      obtain ⟨v,hv⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hep)
      have hsum : U+e≤U*e+1 := by rw [hu,hv]; nlinarith only [Nat.zero_le (u*v)]
      nlinarith only [hsum,hUe,Nat.mul_le_mul_left t hh,ht]
    have hsize : 4*t*q+4 ≤ B+t := by
      rw [← he,hseq]
      have hwu : U≤w*U := by simpa using Nat.mul_le_mul_right U hw
      calc
        _ ≤ U*e*q+4*(U*h) := Nat.add_le_add (Nat.mul_le_mul_right q hprod)
          (Nat.mul_le_mul_left 4 (Nat.mul_pos hU hh))
        _ = U*(q*e+4*h) := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ hwu
    obtain ⟨d,hd⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ht)
    rw [hd] at hsize
    nlinarith only [hsize,hB,Nat.mul_le_mul_left d hq]
  · rw [hzero] at hbal
    have hseq : s=4*h := by omega
    have hbt : B+t=t*(20*w*h^2) := by rw [← he,hzero,hseq]; ring
    have Hl : 0<20*w*h^2 := by positivity
    obtain ⟨u,hu⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt Hl)
    have hb' : B=t*u := by rw [hu,Nat.mul_succ] at hbt; omega
    have hm := hA u (hb' ▸ Nat.dvd_mul_left u t)
    have h4 : 20*w*h^2=4*(5*w*h^2) := by ring
    omega
  · let j := U-5*t*h
    have hj : 0<j := by dsimp [j]; omega
    have hu : U=5*t*h+j := by dsimp [j]; omega
    rw [hu,Nat.mul_add] at hbal
    have hsj : s+j*q=4*h := by rw [Nat.mul_comm j q]; omega
    have hid : 4*(B+t)=(5*(w*t*j*s))*q+5*w*t*s^2+4*w*j*s := by
      calc
        _ = 5*w*t*s*(4*h)+4*w*j*s := by rw [← he,hu]; ring
        _ = _ := by rw [← hsj]; ring
    have hws : 0<w*s^2 := by positivity
    have hwt : 5*t≤5*w*t*s^2 := by nlinarith only [Nat.mul_le_mul_left t hws]
    have hj0 := Nat.zero_le (4*w*j*s)
    have hcoeff : 5*(w*t*j*s)*q<16*q := by omega
    have hsmall := Nat.lt_of_mul_lt_mul_right hcoeff
    have hjs : j*s≤3 := by
      have h1 := Nat.mul_le_mul_right (j*s) (Nat.mul_pos hw ht)
      nlinarith only [h1,hsmall]
    have hjb : j≤3 := (by simpa using Nat.mul_le_mul_left j hs : j≤j*s).trans hjs
    have hsb : s≤3 := (by simpa using Nat.mul_le_mul_right s hj : s≤j*s).trans hjs
    have hmod : (s+j)%4=0 := by
      have hm := congrArg (fun a : ℕ => a%4) hsj
      simp only [Nat.mul_mod_right] at hm
      have hmodEq : s+j*q ≡ s+j [MOD 4] := by simpa using (show q ≡ 1 [MOD 4] from hq4).mul_left j |>.add_left s
      exact Eq.trans (show (s+j)%4=(s+j*q)%4 from hmodEq.symm) hm
    have hcases : (j=1 ∧ s=3) ∨ (j=3 ∧ s=1) := by
      interval_cases j <;> interval_cases s <;> omega
    rcases hcases with ⟨hj1,hs3⟩ | ⟨hj1,hs3⟩ <;> rw [hj1,hs3] at hsmall hid <;>
      have hww : w=1 ∧ t=1 := by constructor <;> nlinarith only [hsmall,hw,ht,Nat.mul_le_mul_left w ht,Nat.mul_le_mul_right t hw]
    all_goals obtain ⟨rfl,rfl⟩ := hww
    · apply no_lines h13 (Or.inr (by nlinarith only [hid]))
    · apply no_lines h13 (Or.inl (by nlinarith only [hid]))


/-- If the complementary head factor is at most 4q, the Type II pivot
cannot contain the head prime q on this residual progression. -/
theorem pivot_coprime {p q B w r s k h : ℕ} (hq : q.Prime)
    (hp : p + 4 = 5 * q * B) (hb : B ≤ 4*q) (h13 : q*B%13=1)
    (head : ∀ d : ℕ, d ∣ q*B → d%4=1)
    (hw : 0<w) (hr : 0<r) (hs : 0<s) (hk : 0<k) (hh : 0<h)
    (he : 5*(w*r*s)=p+k) (hsum : r+s=k*h) : ¬q ∣ w*r*s := by
  rintro ⟨z,hz⟩
  have hqpos := hq.pos
  have hq4 := head q (Nat.dvd_mul_right q B)
  have hB4 : ∀ d : ℕ, d ∣ B → d%4=1 := fun d hd =>
    head d (dvd_trans hd (Nat.dvd_mul_left B q))
  have he' : 5*(q*z)+4=5*(q*B)+k := by rw [← hz, he]; nlinarith only [hp]
  have hle : B ≤ z := by
    by_contra! hlt
    have H := Nat.mul_le_mul_left q (show z+1 ≤ B by omega)
    rw [Nat.mul_add, Nat.mul_one] at H
    omega
  obtain ⟨t,htz⟩ := Nat.exists_eq_add_of_le hle
  rw [htz] at he' hz
  have hke : k=5*t*q+4 := by nlinarith only [he']
  by_cases ht0 : t=0
  · subst t
    simp only [Nat.add_zero] at hz
    have rdiv : r ∣ q*B := by rw [← hz]; exact ⟨w*s, by ring⟩
    have sdiv : s ∣ q*B := by rw [← hz]; exact ⟨w*r, by ring⟩
    have h1 := head r rdiv
    have h2 := head s sdiv
    simp only [Nat.mul_zero, Nat.zero_mul, Nat.zero_add] at hke
    rw [hke] at hsum
    omega
  have ht : 0<t := Nat.pos_of_ne_zero ht0
  have fact : q ∣ w*r*s := ⟨B+t,hz⟩
  rcases hq.dvd_mul.mp fact with hwr | hqs
  · rcases hq.dvd_mul.mp hwr with hqw | hqr
    · obtain ⟨W,hW⟩ := hqw
      have hw' : 0<W := by apply Nat.pos_of_ne_zero; intro h0; rw [h0,Nat.mul_zero] at hW; omega
      have heW : W*r*s=B+t := Nat.eq_of_mul_eq_mul_left hqpos (by rw [← hz,hW]; ring)
      have hrs : r+s≤r*s+1 := by
        obtain ⟨a,ha⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
        obtain ⟨b,hb'⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
        rw [ha,hb']; nlinarith only [Nat.zero_le (a*b)]
      have hrs' : r*s ≤ B+t := by
        rw [← heW, Nat.mul_assoc]; simpa only [Nat.one_mul] using Nat.mul_le_mul_right (r*s) hw'
      have hkh : k ≤ r+s := by rw [hsum]; simpa using Nat.mul_le_mul_left k hh
      obtain ⟨a,ha⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
      rw [ha] at hke hrs'
      nlinarith only [hqpos,hke,hrs',hrs,hkh,hb,Nat.mul_le_mul_left a hqpos]
    · obtain ⟨U,hu⟩ := hqr
      have hU : 0<U := by apply Nat.pos_of_ne_zero; intro h0; rw [h0,Nat.mul_zero] at hu; omega
      apply prime_in_ratio hqpos hq4 hb h13 hB4 hw hU hs ht hh
      · apply Nat.eq_of_mul_eq_mul_left hqpos
        rw [← hz,hu]; ring
      · rw [← hu,hsum,hke]; ring
  · obtain ⟨U,hu⟩ := hqs
    have hU : 0<U := by apply Nat.pos_of_ne_zero; intro h0; rw [h0,Nat.mul_zero] at hu; omega
    apply prime_in_ratio hqpos hq4 hb h13 hB4 hw hU hr ht hh
    · apply Nat.eq_of_mul_eq_mul_left hqpos
      rw [← hz,hu]; ring
    · rw [← hu,Nat.add_comm s r,hsum,hke]; ring

#print axioms pivot_coprime

end SierpinskiBalancedHead
