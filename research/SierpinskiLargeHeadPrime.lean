import SierpinskiHeadShift
import SierpinskiFixedDenominator
import Mathlib.Tactic

/-! A sufficiently large prime dividing the H2 head cannot divide a successful bounded pivot. -/

namespace SierpinskiLargeHeadPrime

private theorem same_residue {k a b u v : ℕ} (ha : a<k) (hb : b<k)
    (he : a+k*u=b+k*v) : a=b := by
  have h := congrArg (fun n : ℕ => n%k) he
  simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using h

private theorem small_pair {a b c Q U V : ℕ}
    (hb : 0<b) (hc : c=a+b) (hQ : 4*c<Q)
    (hA : ∀ d : ℕ, d ∣ a → d%4=1) (hU : 0<U) (hV : 0<V)
    (hd : U*V ∣ c) (hk : 5*b*Q+4 ∣ Q*U+V) : False := by
  have hcpos : 0<c := by omega
  have hUV := Nat.le_of_dvd hcpos hd
  have hUc : U≤c := (by simpa using Nat.mul_le_mul_left U hV : U≤U*V).trans hUV
  have hVc : V≤c := (by simpa using Nat.mul_le_mul_right V hU : V≤U*V).trans hUV
  obtain ⟨h,hh⟩ := hk
  have hbase : Q+1≤5*b*Q+4 := by nlinarith [Nat.mul_le_mul_right Q hb]
  have hbound : (5*b*Q+4)*h≤(5*b*Q+4)*c := by
    rw [← hh]
    calc
      Q*U+V ≤ Q*c+c := Nat.add_le_add (Nat.mul_le_mul_left Q hUc) hVc
      _ = (Q+1)*c := by ring
      _ ≤ _ := Nat.mul_le_mul_right c hbase
  have hhc : h≤c := Nat.le_of_mul_le_mul_left hbound (by positivity)
  have hVeq : V=4*h := same_residue (by omega : V<Q) (by omega)
    (show V+Q*U=4*h+Q*(5*b*h) by calc
      _ = Q*U+V := by omega
      _ = _ := by rw [hh]; ring)
  have hUeq : U=5*b*h := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0<Q)
    rw [hVeq] at hh
    nlinarith only [hh]
  obtain ⟨z,hz⟩ := hd
  have hprod : a+b=b*(20*h^2*z) := by rw [← hc,hz,hUeq,hVeq]; ring
  have hpos : 0<20*h^2*z := by by_contra! hn; rw [show 20*h^2*z=0 by omega,mul_zero] at hprod; omega
  obtain ⟨w,hw⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
  have haw : a=b*w := by rw [hw,Nat.mul_succ] at hprod; omega
  have hwmod := hA w (haw ▸ Nat.dvd_mul_left w b)
  have h4 : 20*h^2*z=4*(5*h^2*z) := by ring
  clear * - hwmod hw h4
  omega

/-- The normalized sum target already fails when the prime exceeds four times c. -/
theorem no_factor_pair {a b c Q u v : ℕ} (hb : 0<b) (hc : c=a+b) (hQ : Q.Prime)
    (hlarge : 4*c<Q) (hA : ∀ d : ℕ, d ∣ a → d%4=1)
    (hu : 0<u) (hv : 0<v) (hd : u*v ∣ c*Q) (hk : 5*b*Q+4 ∣ u+v) : False := by
  by_cases hq : Q ∣ u*v
  · rcases hQ.dvd_mul.mp hq with ⟨U,hU⟩ | ⟨V,hV⟩
    · subst u
      apply small_pair hb hc hlarge hA (Nat.pos_of_mul_pos_left hu) hv _ hk
      apply Nat.dvd_of_mul_dvd_mul_left hQ.pos
      simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hd
    · subst v
      apply small_pair hb hc hlarge hA (Nat.pos_of_mul_pos_left hv) hu _
        (by simpa [Nat.add_comm] using hk)
      apply Nat.dvd_of_mul_dvd_mul_left hQ.pos
      simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hd
  · have hs := (hQ.coprime_iff_not_dvd.mpr hq).symm.dvd_of_dvd_mul_right hd
    have hprod := Nat.le_of_dvd (by omega : 0<c) hs
    have huc := (by simpa using Nat.mul_le_mul_left u hv : u≤u*v).trans hprod
    have hvc := (by simpa using Nat.mul_le_mul_right v hu : v≤u*v).trans hprod
    have hmin := Nat.le_of_dvd (by omega : 0<u+v) hk
    nlinarith [Nat.mul_le_mul_right Q hb]

/-- The target 5d+1 fails for every divisor d of the pivot square. -/
theorem no_square_target {a b c Q d : ℕ} (ha : 0<a) (hb : 0<b) (hc : c=a+b)
    (hbound : c≤3*a) (hQ : Q.Prime) (hlarge : 40*a^2<Q) (hd : d ∣ (c*Q)^2)
    (hk : 5*b*Q+4 ∣ 5*d+1) : False := by
  let k := 5*b*Q+4
  have hkQ : 5*Q≤k := by dsimp [k]; nlinarith [Nat.mul_le_mul_right Q hb]
  have hc2 : c^2≤9*a^2 := by nlinarith [Nat.pow_le_pow_left hbound 2]
  rw [Nat.mul_pow] at hd
  obtain ⟨e,f,he,hf,rfl⟩ := Nat.dvd_mul.mp hd
  have hcpos : 0<c := by omega
  have hec := Nat.le_of_dvd (by positivity : 0<c^2) he
  have hb2 : b^2≤4*a^2 := by nlinarith [Nat.pow_le_pow_left (by omega : b≤2*a) 2]
  obtain ⟨i,hi,rfl⟩ := (Nat.dvd_prime_pow hQ).mp hf
  interval_cases i
  · simp only [pow_zero,mul_one] at hk
    have hh := Nat.le_of_dvd (by omega : 0<5*e+1) hk
    change k≤5*e+1 at hh
    omega
  · simp only [pow_one] at hk
    obtain ⟨h,hh⟩ := hk
    have hbk : b<k := by nlinarith [Nat.le_self_pow (by decide : 2≠0) a]
    have h4e : 4*e<k := by omega
    have hbe : b=4*e := same_residue hbk h4e
      (show b+k*e=4*e+k*(b*h) by
        calc
          _ = b*(5*(e*Q)+1)+4*e := by dsimp [k]; ring
          _ = _ := by rw [hh]; dsimp [k]; ring)
    rw [hbe] at hh
    have hk4 : 5*(4*e)*Q+4=4*(5*(e*Q)+1) := by ring
    rw [hk4] at hh
    have hcanc : 1=4*h := Nat.eq_of_mul_eq_mul_left (by positivity : 0<5*(e*Q)+1)
      (show (5*(e*Q)+1)*1=(5*(e*Q)+1)*(4*h) by calc
        _ = 5*(e*Q)+1 := by ring
        _ = _ := by exact hh.trans (by ring))
    omega
  · have hh : k ∣ 16*e+5*b^2 := by
      have hz : k ∣ e*k^2+(16*e+5*b^2) := by
        rw [show e*k^2+(16*e+5*b^2)=5*b^2*(5*(e*Q^2)+1)+(8*e)*k by dsimp [k]; ring]
        exact dvd_add (dvd_mul_of_dvd_right hk _) (Nat.dvd_mul_left k _)
      exact (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right (dvd_pow_self k (by decide : 2≠0)) e)).mpr hz
    have hz := Nat.le_of_dvd (by positivity : 0<16*e+5*b^2) hh
    omega

/-- If A=aQ and Q>40a² is prime, every bounded pivot in the normalized
divisor search is coprime to Q on the neutral head. -/
theorem avoids_large_head_prime {p a Q M : ℕ} (hQ : Q.Prime) (ha : 0<a)
    (hpA : p+4=5*(a*Q)) (hlarge : 40*a^2<Q)
    (hA : ∀ d : ℕ, d ∣ a*Q → d%4=1)
    (hl : p<5*M) (hu : 5*M≤3*p)
    (hw : (∃ u v : ℕ, u*v ∣ M ∧ 5*M-p ∣ u+v) ∨
          (∃ d : ℕ, d ∣ M^2 ∧ 5*M-p ∣ 5*d+1)) : ¬ Q ∣ M := by
  rintro ⟨c,hcM⟩
  have hM : M=c*Q := hcM.trans (Nat.mul_comm _ _)
  have hMpos : 0<M := by omega
  have hle : a≤c := Nat.le_of_mul_le_mul_right (by rw [← hM]; omega) hQ.pos
  have hle3 : c≤3*a := by
    have hh : c*Q≤(3*a)*Q := by rw [← hM,Nat.mul_assoc]; omega
    exact Nat.le_of_mul_le_mul_right hh hQ.pos
  by_cases he : a=c
  · have heM : M=a*Q := he ▸ hM
    rcases hw with ⟨u,v,hd,hk⟩ | ⟨d,hd,hk⟩
    · have hesc := SierpinskiHeadShift.first_factors_escape_h2_head hpA hA hl hd hk
      exact hesc ⟨(Nat.dvd_mul_right u v).trans (heM ▸ hd),
        (Nat.dvd_mul_left v u).trans (heM ▸ hd)⟩
    · exact (SierpinskiHeadShift.second_target_not_dvd_h2_head hpA hA hl hd hk) (heM ▸ hd)
  let b := c-a
  have hb : 0<b := by dsimp [b]; omega
  have hc : c=a+b := by dsimp [b]; omega
  have hk : 5*M-p=5*b*Q+4 := by
    have heq : 5*M=5*(a*Q)+5*b*Q := by rw [hM,hc]; ring
    omega
  rcases hw with ⟨u,v,hd,hk'⟩ | ⟨d,hd,hk'⟩
  · have huv := Nat.pos_of_dvd_of_pos hd hMpos
    apply no_factor_pair hb hc hQ _ (fun d h => hA d (h.trans (Nat.dvd_mul_right a Q)))
      (Nat.pos_of_mul_pos_right huv) (Nat.pos_of_mul_pos_left huv) (hM ▸ hd) (hk ▸ hk')
    have ha2 := Nat.le_self_pow (by decide : 2≠0) a
    omega
  · exact no_square_target ha hb hc hle3 hQ hlarge (hM ▸ hd) (hk ▸ hk')

/-- In any completion with a bounded first denominator, that denominator
avoids the large head prime. In particular this applies to the smallest
denominator of each decomposition. -/
theorem split_avoids_prime {p a Q M y z : ℕ} (hp : p.Prime) (hp5 : 5<p)
    (hQ : Q.Prime) (ha : 0<a) (hpA : p+4=5*(a*Q)) (hlarge : 40*a^2<Q)
    (hA : ∀ d : ℕ, d ∣ a*Q → d%4=1) (hl : p<5*M) (hu : 5*M≤3*p)
    (hy : 0<y) (hz : 0<z) (hsplit : 5*M*y*z=p*(M*y+M*z+y*z)) : ¬ Q ∣ M := by
  have hm : 0<M := by omega
  have hpM := hp.coprime_iff_not_dvd.mpr
    (fun hd : p ∣ M => (by omega : ¬ p≤M) (Nat.le_of_dvd hm hd))
  have hpFive := hp.coprime_iff_not_dvd.mpr
    (fun hd : p ∣ 5 => (by omega : ¬ p≤5) (Nat.le_of_dvd (by decide) hd))
  have hkp : (5*M-p).Coprime p :=
    (Nat.coprime_sub_self_left hl.le).mpr (hpFive.mul_right hpM).symm
  have hkm : (5*M-p).Coprime M := by
    change (5*M-p).gcd M=1
    rw [Nat.gcd_sub_left_left_of_dvd M hl.le (Nat.dvd_mul_left M 5)]
    exact hpM
  apply avoids_large_head_prime hQ ha hpA hlarge hA hl hu
  obtain ⟨d,hd,h|h⟩ := (SierpinskiFixedDenominator.fixed_denominator_iff_offsets
    hp (by omega : 0<5*M-p) hm hkp hkm (by omega)).mp ⟨y,z,hy,hz,hsplit⟩
  · obtain ⟨u,v,_,hd',hk⟩ := (SierpinskiHeadShift.first_target_iff_factors hm hkm).mp ⟨d,hd,h⟩
    exact Or.inl ⟨u,v,hd',hk⟩
  · exact Or.inr ⟨d,hd,h⟩

#print axioms split_avoids_prime

#print axioms avoids_large_head_prime

#print axioms no_factor_pair
#print axioms no_square_target

end SierpinskiLargeHeadPrime
