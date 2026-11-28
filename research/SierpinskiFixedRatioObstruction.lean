import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Fixed ratios in the prime normal form at the compatible residue conditions
`p = 1` away from 5 and `p = 21` at 5. -/

namespace SierpinskiFixedRatioObstruction

private theorem profile_bound {e E R X Y t : ℤ}
    (he : e = 5 * E) (hR : 0 < R) (hX : 0 < X) (hY : 0 < Y) (ht : 0 < t)
    (hbal : 5 * t * R * X * Y = e * R + X + Y)
    (hfirst : e ≤ t * R * X + 4) (hsecond : e ≤ X + 21 * Y) : False := by
  let d := t * X * Y - E
  have h1 : X + Y = 5 * R * d := by
    dsimp [d]
    rw [he] at hbal
    linarith only [hbal]
  have hd : 0 < d := by
    by_contra! hn
    have H := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 5 * R by omega) hn
    omega
  have h2 : 5 * t * X * Y = e + 5 * d := by dsimp [d]; rw [he]; ring
  have hdle : 5 * d ≤ X + Y := by
    rw [h1]
    have H := mul_le_mul_of_nonneg_right (show 5 ≤ 5 * R by omega) hd.le
    linarith only [H]
  have hRle : 5 * R ≤ X + Y := by
    rw [h1]
    simpa using mul_le_mul_of_nonneg_left (show 1 ≤ d by omega) (show 0 ≤ 5 * R by omega)
  have hxy : X ≤ X * Y := by
    simpa using mul_le_mul_of_nonneg_left (show 1 ≤ Y by omega) hX.le
  have hmiddle : 5 * (X * Y) ≤ 5 * t * X * Y := by
    have H := mul_le_mul_of_nonneg_right (show 5 ≤ 5 * t by omega) (mul_nonneg hX.le hY.le)
    linarith only [H]
  have h3 : 3 * X * Y ≤ 22 * Y := by linarith only [hsecond, h2, hdle, hmiddle, hxy]
  have hX7 : X ≤ 7 := by
    by_contra! bad
    have H := mul_lt_mul_of_pos_right (show 22 < 3*X by omega) hY
    linarith only [H,h3]
  have htx : X ≤ t * X := by simpa using mul_le_mul_of_nonneg_right (show 1 ≤ t by omega) hX.le
  have hsum : 4 + X + Y ≤ t * X * (5 + Y) := by
    have H := mul_le_mul_of_nonneg_right (show 1 ≤ t * X by omega) (show 0 ≤ 4 + Y by omega)
    linarith only [H, htx]
  have h4 : (5 * Y) * (t * X) ≤ (R + 5 + Y) * (t * X) := by
    linarith only [hfirst, h2, hdle, hsum]
  have hy1 : Y = 1 := by
    have H : 5 * Y ≤ R + 5 + Y := by
      by_contra! bad
      exact (not_lt_of_ge h4) (mul_lt_mul_of_pos_right bad (mul_pos ht hX))
    omega
  have hrd : R * d = 1 := by
    rw [hy1, show 5*R*d=5*(R*d) by ring] at h1
    have H : 0 < R*d := mul_pos hR hd
    omega
  have hr1 : R = 1 := by
    have H := mul_le_mul_of_nonneg_left (show 1 ≤ d by omega) hR.le
    have hle : R ≤ R*d := by simpa using H
    omega
  have hd1 : d = 1 := by simpa [hr1] using hrd
  rw [hr1, hd1, hy1] at h1
  have hx4 : X = 4 := by omega
  rw [hx4, hy1, hd1] at h2
  rw [hr1, hx4] at hfirst
  omega

private theorem oriented {e E R S h t k : ℤ}
    (he : e = 5 * E) (hR : 0 < R) (hS : 0 < S) (hh : 0 < h) (ht : 0 < t)
    (hsum : k * h = e * R + S) (hk : k + 1 = 5 * t * R * S)
    (hres : 5 * e ∣ k + 21) : False := by
  obtain ⟨u, hu⟩ := hres
  have hbal : 5 * t * R * S * h = e * R + S + h := by
    calc
      _ = (k+1)*h := by rw [hk]
      _ = _ := by rw [add_mul, hsum]; ring
  have hdiv1 : e ∣ t * R * S + 4 := ⟨u, by linarith only [hu, hk]⟩
  have hdiv2 : e ∣ S + 21 * h := by
    refine ⟨5*u*h-R, ?_⟩
    have H := congrArg (fun z : ℤ => z*h) hu
    linarith only [H, hsum]
  exact profile_bound he hR hS hh ht hbal (Int.le_of_dvd (by positivity) hdiv1)
    (Int.le_of_dvd (by positivity) hdiv2)

/-- For the reduced ratios `e*R,S`, `e` contains the positive power of 5.
Neither orientation of `5*r*s ∣ p+k` or `5*r*s ∣ p*k+1` can accommodate
the simultaneous residues of `p` modulo `5*e` and away from 5. -/
theorem fixed_ratios {e E R S h t k : ℤ}
    (he : e = 5 * E) (hR : 0 < R) (hS : 0 < S) (hh : 0 < h) (ht : 0 < t)
    (hsum : k * h = e * R + S) (hk : k + 1 = 5 * t * R * S) :
    ¬ (5 * e ∣ k + 21 ∨ 5 * e ∣ 21 * k + 1) := by
  rintro (H | H)
  · exact oriented he hR hS hh ht hsum hk H
  · let f := 5 * t * R * h - 1
    have hf : f + 1 = 5*t*R*h := by dsimp [f]; ring
    have hfs : f * S = e * R + h := by
      have H' := congrArg (fun z : ℤ => z*h) hk
      dsimp [f] at *
      linarith only [H', hsum]
    have hkf : k * f = 5*t*e*R^2 + 1 := by
      dsimp [f]
      calc
        k*(5*t*R*h-1) = 5*t*R*(k*h)-k := by ring
        _ = _ := by rw [hsum]; linarith only [hk]
    obtain ⟨u,hu⟩ := H
    have hfres : 5*e ∣ f+21 := by
      refine ⟨u*f-21*t*R^2, ?_⟩
      have H' := congrArg (fun z : ℤ => z*f) hu
      linarith only [H', hkf]
    exact oriented he hR hh hS ht hfs hf hfres

/-- The remaining case, when both fixed ratios are units at 5. -/
theorem unit_ratios {R S h k : ℤ} (hR : 0<R) (hS : 0<S) (hh : 0<h) (hk : 0<k)
    (hsum : k*h=R+S) : ¬ 5*R*S ∣ k+1 := by
  intro H
  have hle := Int.le_of_dvd (by omega : 0<k+1) H
  have hkh : k ≤ k*h := by simpa using mul_le_mul_of_nonneg_left (show 1≤h by omega) hk.le
  have h1 : R ≤ R*S := by simpa using mul_le_mul_of_nonneg_left (show 1≤S by omega) hR.le
  have h2 : S ≤ R*S := by simpa using mul_le_mul_of_nonneg_right (show 1≤R by omega) hS.le
  have h3 := mul_pos hR hS
  linarith only [hle,hkh,hsum,h1,h2,h3]


/-- A fixed pair of reduced ratios cannot cover this progression in the
original divisibility normal form. The two congruences can be imposed
simultaneously when the 5-free part `R*S` is coprime to 5. -/
theorem fixed_progression {p e R S k h : ℤ}
    (he : e = 1 ∨ 5 ∣ e) (hR : 0<R) (hS : 0<S) (hk : 0<k) (hh : 0<h)
    (hsum : k*h=e*R+S) (haway : 5*R*S ∣ p-1) (hat : 5*e ∣ p-21) :
    ¬ (5*e*R*S ∣ p+k ∨ 5*e*R*S ∣ p*k+1) := by
  obtain ⟨z,hz⟩ := haway
  obtain ⟨j,hj⟩ := hat
  intro H
  have hb : 5*R*S ∣ k+1 := by
    rcases H with ⟨u,hu⟩ | ⟨u,hu⟩
    · exact ⟨e*u-z, by linarith only [hu,hz]⟩
    · exact ⟨e*u-z*k, by linarith only [hu,congrArg (fun x : ℤ => x*k) hz]⟩
  rcases he with he | ⟨E,hE⟩
  · rw [he,one_mul] at hsum
    exact unit_ratios hR hS hh hk hsum hb
  obtain ⟨t,ht⟩ := hb
  have htpos : 0<t := by
    by_contra! hn
    have H' := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 5*R*S by positivity) hn
    omega
  have hn := fixed_ratios hE hR hS hh htpos hsum
    (show k+1=5*t*R*S by rw [ht]; ring)
  apply hn
  rcases H with ⟨u,hu⟩ | ⟨u,hu⟩
  · exact Or.inl ⟨R*S*u-j,by linarith only [hu,hj]⟩
  · exact Or.inr ⟨R*S*u-j*k,by linarith only [hu,congrArg (fun x : ℤ => x*k) hj]⟩

/-- The affine Type I identity with fixed `r,W,e` and weight `e*W`
also misses the profile if the entire power of 5 is contained in the weight.
Here `f*k=5*(e*W)*r²+1` and the progression would require
`5*(e*W)*r ∣ p+f`. -/
theorem affine_progression {p e W r f k : ℤ}
    (he : e=1 ∨ 5 ∣ e) (hW : 0<W) (hr : 0<r) (hf : 0<f) (hk : 0<k)
    (hprod : f*k=5*e*W*r^2+1) (haway : 5*W*r ∣ p-1) (hat : 5*e ∣ p-21) :
    ¬ 5*e*W*r ∣ p+f := by
  obtain ⟨z,hz⟩ := haway
  obtain ⟨j,hj⟩ := hat
  rintro ⟨u,hu⟩
  let X := e*u-z
  have hfx : f+1=5*W*r*X := by dsimp [X]; linarith only [hz,hu]
  let Y := X*k-e*r
  have hky : k+1=5*W*r*Y := by
    dsimp [Y]
    linarith only [congrArg (fun v : ℤ => v*k) hfx,hprod]
  have pos {v a : ℤ} (ha : 0<a) (hv : a+1=5*W*r*v) : 0<v := by
    by_contra! hn
    have H := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 5*W*r by positivity) hn
    omega
  have hx := pos hf hfx
  have hy := pos hk hky
  have hfy : f*Y=e*r+X := by
    have H : (5*W*r)*(f*Y)=(5*W*r)*(e*r+X) := by
      linarith only [congrArg (fun v : ℤ => f*v) hky,hprod,hfx]
    exact mul_left_cancel₀ (show 5*W*r ≠ 0 by positivity) H
  rcases he with he | ⟨E,hE⟩
  · rw [he,one_mul] at hfy
    exact unit_ratios hr hx hy hf hfy ⟨W,by rw [hfx]; ring⟩
  have H := fixed_ratios hE hr hx hy hW hfy (show f+1=5*W*r*X from hfx)
  exact H (Or.inl ⟨W*r*u-j,by linarith only [hu,hj]⟩)

#print axioms fixed_progression
#print axioms affine_progression

#print axioms fixed_ratios
#print axioms unit_ratios

end SierpinskiFixedRatioObstruction
