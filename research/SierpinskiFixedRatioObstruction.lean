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

#print axioms fixed_ratios
#print axioms unit_ratios

end SierpinskiFixedRatioObstruction
