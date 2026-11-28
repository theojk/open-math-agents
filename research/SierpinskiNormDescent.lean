import SierpinskiNormParameter

namespace SierpinskiNormDescent

/-- Translate both vectors along the perpendicular to their fixed difference.
The determinant changes by a multiple of the squared length of the difference. -/
theorem shear {A x y u v : ℤ} (hX : A=x^2+y^2) (hU : 4*A-3=u^2+v^2) (k : ℤ) :
    let q := 2*x-u
    let r := 2*y-v
    let C := q^2+r^2
    let e := x*v-y*u
    let B := A+2*k*e+k^2*C
    let X := x-k*r
    let Y := y+k*q
    let U := u-2*k*r
    let V := v+2*k*q
    B=X^2+Y^2 ∧ 4*B-3=U^2+V^2 ∧ X*V-Y*U=e+k*C := by
  dsimp only
  exact ⟨by linear_combination hX,by linear_combination hU,by ring⟩

/-- For large enough A, sorting the vectors guarantees that one elementary
translation strictly lowers A while preserving both norm equations. -/
theorem descent {A x y u v : ℤ} (hA : 7 ≤ A) (hy : 0 ≤ y) (hxy : y ≤ x)
    (hv : 0 ≤ v) (huv : v ≤ u) (hX : A=x^2+y^2) (hU : 4*A-3=u^2+v^2) :
    let q := 2*x-u
    let r := 2*y-v
    let C := q^2+r^2
    let e := x*v-y*u
    ∃ B X Y U V : ℤ, 0 < B ∧ B<A ∧ B=A+C-2*|e| ∧
      B=X^2+Y^2 ∧ 4*B-3=U^2+V^2 ∧ q=2*X-U ∧ r=2*Y-V := by
  let b := x*u+y*v
  let e := x*v-y*u
  let t := 2*A-b
  let C := (2*x-u)^2+(2*y-v)^2
  have hx := hy.trans hxy
  have hu := hv.trans huv
  have hb : 0 ≤ b := add_nonneg (mul_nonneg hx hu) (mul_nonneg hy hv)
  have hc : x*v+y*u ≤ b := by
    dsimp [b]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr huv)]
  have he1 : e ≤ b := by dsimp [e]; linarith only [hc,mul_nonneg hy hu]
  have he2 : -e ≤ b := by dsimp [e]; linarith only [hc,mul_nonneg hx hv]
  have he3 : e^2 ≤ b^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr he1) (show 0 ≤ b+e by linarith only [he2])]
  have hnorm : b^2+e^2=A*(4*A-3) := by
    calc
      _ = (x^2+y^2)*(u^2+v^2) := by dsimp [b,e]; ring
      _ = _ := by rw [← hX,← hU]
  have hbt : 4*A ≤ 3*b := by
    by_contra! h
    have hdiff := mul_pos (sub_pos.mpr h) (show 0 < 4*A+3*b by omega)
    have hlarge := mul_nonneg (show 0 ≤ A by omega) (show 0 ≤ 4*A-27 by omega)
    nlinarith only [hlarge,hdiff,he3,hnorm]
  obtain ⟨ht,_,htn,_,htC⟩ := SierpinskiNormParameter.smaller_parameter
    (show 1<A by omega) hy hxy hv huv hX hU (show 5*A-4+4=5*A by ring)
  change 0<t at ht
  change A*(4*t-3)=t^2+e^2 at htn
  change 4*t-3=C at htC
  have hta : 3*t ≤ 2*A := by dsimp [t]; omega
  have hbig : C < 2*|e| := by
    by_contra! h
    have hs := mul_self_le_mul_self (by positivity : 0 ≤ 2*|e|) h
    have hab : |e| * |e| = e^2 := by
      rcases le_or_gt 0 e with h | h
      · rw [abs_of_nonneg h]; ring
      · rw [abs_of_neg h]; ring
    have hterm := mul_nonneg (show 0 ≤ 4*t-3 by omega) (show 0 ≤ 4*A-6*t by omega)
    have hpos := mul_nonneg (show 0 ≤ t-1 by omega) (show 0 ≤ 4*t+10 by omega)
    rw [← htC] at hs
    nlinarith only [hs,hab,hterm,hpos,htn]
  have build (k : ℤ) (hk : k^2=1) (he : k*e= -|e|) :
      ∃ B X Y U V : ℤ, 0<B ∧ B<A ∧ B=A+C-2*|e| ∧ B=X^2+Y^2 ∧
        4*B-3=U^2+V^2 ∧ 2*x-u=2*X-U ∧ 2*y-v=2*Y-V := by
    obtain ⟨h1,h2,_⟩ := shear hX hU k
    let B := A+2*k*e+k^2*C
    have heq : B=A+C-2*|e| := by dsimp [B]; rw [hk,one_mul, mul_assoc 2 k e,he]; ring
    have hbelow : B<A := by omega
    have hpos : 0<B := by
      change 4*B-3=_ at h2
      nlinarith only [h2,sq_nonneg (u-2*k*(2*y-v)),sq_nonneg (v+2*k*(2*x-u))]
    exact ⟨B,_,_,_,_,hpos,hbelow,heq,h1,h2,by ring,by ring⟩
  by_cases he : 0 ≤ e
  · exact build (-1) (by decide) (by rw [abs_of_nonneg he]; ring)
  · exact build 1 (by decide) (by rw [abs_of_neg (lt_of_not_ge he)]; ring)


/-- Every odd pair above the bound has an even neighbour. At its corresponding
denominator n=5B-4 the identity uses n/2 twice and n once. -/
theorem even_neighbor {A x y u v : ℤ} (hA : 7 ≤ A) (hodd : A%2=1)
    (hy : 0 ≤ y) (hxy : y ≤ x) (hv : 0 ≤ v) (huv : v ≤ u)
    (hX : A=x^2+y^2) (hU : 4*A-3=u^2+v^2) :
    ∃ B X Y U V m : ℤ, 0<B ∧ B<A ∧ B%2=0 ∧ B=X^2+Y^2 ∧ 4*B-3=U^2+V^2 ∧
      0<m ∧ 5*B-4=2*m ∧ 5*m*m*(5*B-4)=(5*B-4)*(m*m+m*(5*B-4)+m*(5*B-4)) := by
  obtain ⟨B,X,Y,U,V,hb,hlt,hf,hx,hu,_,_⟩ := descent hA hy hxy hv huv hX hU
  have hC : (2*x-u)^2+(2*y-v)^2=4*(2*A-(x*u+y*v))-3 := by
    linear_combination -4*hX-hU
  rw [hC] at hf
  have he : B%2=0 := by omega
  let m := (5*B-4)/2
  have hm : 5*B-4=2*m := by dsimp [m]; omega
  refine ⟨B,X,Y,U,V,m,hb,hlt,he,hx,hu,by omega,hm,?_⟩
  rw [hm]
  ring

#print axioms even_neighbor

#print axioms descent

end SierpinskiNormDescent
