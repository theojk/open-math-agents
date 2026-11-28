import SierpinskiPureHeadExample
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic

/-! Construct a solution at an input-dependent head shift w*u² from the
factorization (p+4)/5=w*u*v*Q. -/

namespace SierpinskiHeadPrimeSplit

/-- A positive square shift t² gives two denominators divisible by Q.
The factorization and the two congruences can be checked before construction. -/
theorem construct_square {p Q w u v r t : ℕ} (hp : 0<p) (hw : 0<w) (hu : 0<u) (ht : 0<t)
    (hpA : p+t^2=5*(w*u*v)*Q) (hr : t*r=u+v*Q)
    (hcop : (5*w*u^2+t^2).Coprime (t^2)) (hQF : Q.Coprime (5*w*u^2+t^2))
    (hd : 5*w*u^2+t^2 ∣ v*(2*u+v*Q)) :
    let F := 5*w*u^2+t^2
    let k := (5*w*r^2+1)/F
    let s := t*u*k-r
    let M := w*(t*u)*r
    let y := w*(t*u)*s
    let z := p*w*r*s
    M=(p+t^2)/5+w*u^2 ∧ 0<M ∧ 0<y ∧ 0<z ∧ Q ∣ y ∧ Q ∣ z ∧
      5*M*y*z=p*(M*y+M*z+y*z) := by
  let F := 5*w*u^2+t^2
  let k := (5*w*r^2+1)/F
  let s := t*u*k-r
  have hrp : 0<r := Nat.pos_of_ne_zero (by intro hz; simp [hz] at hr; omega)
  have htu : 0<t*u := Nat.mul_pos ht hu
  have hfac : t^2*(5*w*r^2+1)=F+5*w*Q*(v*(2*u+v*Q)) := by
    have he : (t*r)^2=(u+v*Q)^2 := congrArg (·^2) hr
    dsimp [F]
    nlinarith only [congrArg (fun n : ℕ => 5*w*n) he]
  have hdiv : F ∣ 5*w*r^2+1 := hcop.dvd_of_dvd_mul_left (hfac ▸
    dvd_add (dvd_refl F) (dvd_mul_of_dvd_right hd _))
  have hFk : F*k=5*w*r^2+1 := Nat.mul_div_cancel' hdiv
  have hoff : 5*w*(t*u)*r=p+F := by
    calc
      _ = 5*w*u*(t*r) := by ring
      _ = 5*(w*u*v)*Q+5*w*u^2 := by rw [hr]; ring
      _ = _ := by rw [← hpA]; dsimp [F]; ring
  have hbal : F*(t*u*k)=F*r+(p*r+t*u) := by
    calc
      _ = t*u*(F*k) := by ring
      _ = (5*w*(t*u)*r)*r+t*u := by rw [hFk]; ring
      _ = _ := by rw [hoff]; ring
  have hrlt : r<t*u*k := by
    by_contra! hh
    have hh' := Nat.mul_le_mul_left F hh
    omega
  have hsum : r+s=t*u*k := by dsimp [s]; omega
  have hsp : 0<s := by dsimp [s]; omega
  have hFs : F*s=p*r+t*u := by rw [← hsum,Nat.mul_add] at hbal; omega
  have hqs : Q ∣ s := by
    apply hQF.dvd_of_dvd_mul_left
    rw [hFs]
    have htotal : p*r+t*u+Q*(t*v)=Q*(5*(w*u*v)*r) := by
      calc
        _ = (p+t^2)*r := by nlinarith only [congrArg (fun z : ℕ => t*z) hr]
        _ = _ := by rw [hpA]; ring
    exact (Nat.dvd_add_iff_left (Nat.dvd_mul_right Q _)).mpr (htotal ▸ Nat.dvd_mul_right _ _)
  have htype : 5*w*r*s=p*k+1 := by
    have he : 5*w*r*r+5*w*r*s=(p+F)*k := by
      rw [← hoff,← Nat.mul_add,hsum]; ring
    rw [Nat.add_mul,hFk] at he
    nlinarith only [he]
  have hm : w*(t*u)*r=(p+t^2)/5+w*u^2 := by
    rw [hpA,show 5*(w*u*v)*Q=5*(w*u*v*Q) by ring,Nat.mul_div_cancel_left _ (by decide)]
    calc
      _ = w*u*(t*r) := by ring
      _ = _ := by rw [hr]; ring
  refine ⟨hm,by positivity,show 0<w*(t*u)*s by positivity,
    show 0<p*w*r*s by positivity,dvd_mul_of_dvd_right hqs _,dvd_mul_of_dvd_right hqs _,?_⟩
  change 5*(w*(t*u)*r)*(w*(t*u)*s)*(p*w*r*s)=
    p*((w*(t*u)*r)*(w*(t*u)*s)+(w*(t*u)*r)*(p*w*r*s)+(w*(t*u)*s)*(p*w*r*s))
  calc
    _ = p*w^2*(t*u)*r*s*((t*u)*(5*w*r*s)) := by ring
    _ = p*w^2*(t*u)*r*s*((t*u)+p*(r+s)) := by rw [htype,hsum]; ring
    _ = _ := by ring

theorem construct {p Q w u v r : ℕ} (hp : 0<p) (hw : 0<w) (hu : 0<u)
    (hpA : p+4=5*(w*u*v)*Q) (hr : 2*r=u+v*Q)
    (hcop : (5*w*u^2+4).Coprime 4) (hQF : Q.Coprime (5*w*u^2+4))
    (hd : 5*w*u^2+4 ∣ v*(2*u+v*Q)) :
    let F := 5*w*u^2+4
    let k := (5*w*r^2+1)/F
    let s := 2*u*k-r
    let M := w*(2*u)*r
    let y := w*(2*u)*s
    let z := p*w*r*s
    M=(p+4)/5+w*u^2 ∧ 0<M ∧ 0<y ∧ 0<z ∧ Q ∣ y ∧ Q ∣ z ∧
      5*M*y*z=p*(M*y+M*z+y*z) := by
  exact construct_square (t := 2) hp hw hu (by decide) hpA hr hcop hQF hd

/-- A checked prime-pair instance on the exceptional cofactor-five progression. -/
theorem example_prime_pair :
    Nat.Prime 1178854841 ∧ Nat.Prime 29471371021 ∧
    29471371021 % 20884500=3341521 := by
  refine ⟨?_,?_,by decide⟩
  · refine SierpinskiPureHeadExample.prime_of_lucas_certificate (3 : ZMod 1178854841)
      [2,2,2,5,89,269,1231] (by decide) ?_ (by decide) (by decide)
    simp only [List.forall_mem_cons]
    norm_num
  · refine SierpinskiPureHeadExample.prime_of_lucas_certificate (2 : ZMod 29471371021)
      [2,2,3,3,3,5,7,13,17,35279] (by decide) ?_ (by decide) (by decide)
    simp only [List.forall_mem_cons]
    norm_num

theorem example_split :
    let p : ℕ := 29471371021
    let Q : ℕ := 1178854841
    let M : ℕ := 5894274210
    let y : ℕ := 5990080763531781670
    let z : ℕ := 52027547952768564079060708475062802235
    M=(p+4)/5+5 ∧ Q ∣ y ∧ Q ∣ z ∧ 5*M*y*z=p*(M*y+M*z+y*z) := by decide

#print axioms construct
#print axioms example_prime_pair
#print axioms example_split

end SierpinskiHeadPrimeSplit
