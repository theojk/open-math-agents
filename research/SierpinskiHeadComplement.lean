import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A divisor of the H2 head and a divisor of its complementary factor plus one
give an explicit Type I construction. -/

namespace SierpinskiHeadComplement

/-- The congruence is exactly the condition that the middle denominator's
numerator is divisible by the offset, after removing the factor s. -/
theorem offset_iff {t j : ℕ} (hj : 0<j) : 5*t+4 ∣ 5*t*j^2+1 ↔ 5*t+4 ∣ 4*j^2-1 := by
  have hpos : 0 < 4*j^2 := by positivity
  have heq : (5*t*j^2+1)+(4*j^2-1)=(5*t+4)*j^2 := by
    have ha : 4*j^2-1+1=4*j^2 := by omega
    calc
      _ = 5*t*j^2+(4*j^2-1+1) := by omega
      _ = _ := by rw [ha]; ring
  have hd : 5*t+4 ∣ (5*t*j^2+1)+(4*j^2-1) := heq ▸ Nat.dvd_mul_right _ _
  exact ⟨fun h => (Nat.dvd_add_iff_right h).mpr hd, fun h => (Nat.dvd_add_iff_left h).mpr hd⟩

/-- Put A=tB, write B+1=js, and choose j so that (2j)^2 is one modulo 5t+4.
The first denominator is A+t and the other two are displayed explicitly.
No primality hypothesis is required. -/
theorem split {p t B j s : ℕ} (hp : 0<p) (ht : 0<t) (hA : p+4=5*t*B)
    (hjs : B+1=j*s) (hj : (2*j)^2 % (5*t+4)=1) :
    let k := 5*t+4
    let L := (p*j+s)/k
    let M := t*(B+1)
    let y := t*s*L
    let z := p*t*j*L
    0<M ∧ 0<y ∧ 0<z ∧ 5*M*y*z=p*(M*y+M*z+y*z) := by
  let k := 5*t+4
  have hk : 0<k := by dsimp [k]; omega
  have hjpos : 0<j := by apply Nat.pos_of_ne_zero; rintro rfl; simp at hjs
  have hspos : 0<s := by apply Nat.pos_of_ne_zero; rintro rfl; simp at hjs
  have he : (2*j)^2=4*j^2 := by ring
  rw [he] at hj
  have hfour : k ∣ 4*j^2-1 := by
    have hh : (4*j^2)%k=1 := hj
    have hquot := Nat.mod_add_div (4*j^2) k
    exact ⟨(4*j^2)/k,by omega⟩
  have hw := (offset_iff (t:=t) hjpos).mpr hfour
  have hpM : 5*(t*(B+1))=p+k := by dsimp [k]; rw [Nat.mul_add_one]; linarith only [hA]
  have hsum : (p*j+s)+k*j=s*(5*t*j^2+1) := by
    calc
      _ = (p+k)*j+s := by ring
      _ = _ := by rw [← hpM,hjs]; ring
  have hds : k ∣ p*j+s :=
    (Nat.dvd_add_iff_left (Nat.dvd_mul_right k j)).mpr (hsum ▸ dvd_mul_of_dvd_right hw s)
  let L := (p*j+s)/k
  have hL : k*L=p*j+s := Nat.mul_div_cancel' hds
  have hpos : 0<L := by apply Nat.pos_of_ne_zero; rintro hz; rw [hz,mul_zero] at hL; omega
  refine ⟨by positivity,by exact Nat.mul_pos (Nat.mul_pos ht hspos) hpos,
    by exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hp ht) hjpos) hpos,?_⟩
  change 5*(t*(B+1))*(t*s*L)*(p*t*j*L)=p*((t*(B+1))*(t*s*L)+(t*(B+1))*(p*t*j*L)+(t*s*L)*(p*t*j*L))
  calc
    _ = (p+k)*(t*s*L)*(p*t*j*L) := by rw [hpM]
    _ = p*((t*s*L)*(p*t*j*L)+(t*t*s*j*L)*(k*L)) := by ring
    _ = _ := by rw [hL,hjs]; ring

/-- A sufficient subcase needs only the two complementary head factors. -/
theorem head_product {p t B : ℕ} (hp : 0<p) (ht : 0<t) (hA : p+4=5*t*B)
    (hB : Odd B) (h : 5*t+4 ∣ B*(B+2)) :
    let M := t*(B+1)
    ∃ y z : ℕ, 0<y ∧ 0<z ∧ 5*M*y*z=p*(M*y+M*z+y*z) := by
  obtain ⟨b,hb⟩ := hB
  have hjs : B+1=(b+1)*2 := by omega
  have hs : (2*(b+1))^2=B*(B+2)+1 := by rw [hb]; ring
  have hd : (2*(b+1))^2 % (5*t+4)=1 := by
    rw [hs,Nat.add_mod,Nat.mod_eq_zero_of_dvd h]
    simp [Nat.mod_eq_of_lt (show 1<5*t+4 by omega)]
  obtain ⟨_,hy,hz,he⟩ := split hp ht hA hjs hd
  exact ⟨_,_,hy,hz,he⟩

/-- A prime certified in the project's further-residual example. The two roots
are mixed here: 164 is 1 modulo 163 and -1 modulo 3. -/
theorem further_example :
    let p : ℕ := 402349005103501
    let M := (p+4)/5+97
    ∃ y z : ℕ, 0<y ∧ 0<z ∧ 5*M*y*z=p*(M*y+M*z+y*z) := by
  obtain ⟨_,hy,hz,he⟩ := split (p:=402349005103501) (t:=97) (B:=829585577533)
    (j:=82) (s:=10116897287) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨_,_,hy,hz,he⟩

#print axioms split
#print axioms head_product
#print axioms further_example

end SierpinskiHeadComplement
