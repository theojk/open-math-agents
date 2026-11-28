import SierpinskiFiveCofactor
import Mathlib.Tactic

/-! Splitting a divisor of `p-1` yields a three-term decomposition of `5/p`.
For prime inputs the two summands are coprime, giving a bound on the
divisors that can contribute. -/

namespace SierpinskiPredecessorSplit

/-- If `5km=p+m-1` and `u+v=m-1`, the two divisibilities
give the explicit denominators `km, p*(km/u), p*(km/v)`. -/
theorem construct {p m k u v : ℕ}
    (hp : 0<p) (hm : 0<m) (hk : 0<k)
    (he : 5*(k*m)+1=p+m) (hs : u+v+1=m) (hd1 : u ∣ k*m) (hd2 : v ∣ k*m) :
    let M := k*m
    let y := p*(M/u)
    let z := p*(M/v)
    0<M ∧ 0<y ∧ 0<z ∧ 5*M*y*z=p*(M*y+M*z+y*z) := by
  let a := k*m/u
  let b := k*m/v
  have h1 : u*a=k*m := Nat.mul_div_cancel' hd1
  have h2 : v*b=k*m := Nat.mul_div_cancel' hd2
  have ha := Nat.pos_of_mul_pos_left (show 0<u*a by rw [h1]; positivity)
  have hb := Nat.pos_of_mul_pos_left (show 0<v*b by rw [h2]; positivity)
  change 0<k*m ∧ 0<p*a ∧ 0<p*b ∧ _
  refine ⟨by positivity, by positivity, by positivity, ?_⟩
  change 5*(k*m)*(p*a)*(p*b)=p*((k*m)*(p*a)+(k*m)*(p*b)+(p*a)*(p*b))
  have hbal : 5*(k*m)=p+u+v := by omega
  calc
    _ = (p*a*b)*p*(5*(k*m)) := by ring
    _ = (p*a*b)*p*(p+u+v) := by rw [hbal]
    _ = p*((v*b)*(p*a)+(u*a)*(p*b)+(p*a)*(p*b)) := by ring
    _ = _ := by rw [h1,h2]

private theorem weight_bound {m k w u v : ℤ}
    (hk : 0<k) (hw : 0<w) (hu : 0<u) (hv : 0<v)
    (hs : m=u+v+1) (hprod : w*u*v=k*m) : m ≤ (k+1)*(k+2) := by
  let a := w*u-k
  let b := w*v-k
  have ha : 0<a := by
    by_contra! hn
    have H := mul_nonpos_of_nonpos_of_nonneg hn hv.le
    dsimp [a] at H
    rw [hs] at hprod
    nlinarith only [H,hprod,mul_pos hk (show 0<u+1 by omega)]
  have hb : 0<b := by
    by_contra! hn
    have H := mul_nonpos_of_nonpos_of_nonneg hn hu.le
    dsimp [b] at H
    rw [hs] at hprod
    nlinarith only [H,hprod,mul_pos hk (show 0<v+1 by omega)]
  have hab : a*b=k*(k+w) := by
    dsimp [a,b]
    rw [hs] at hprod
    nlinarith only [congrArg (fun z : ℤ => w*z) hprod]
  have hsum : a+b ≤ k*(k+w)+1 := by
    nlinarith only [hab,mul_nonneg (show 0≤a-1 by omega) (show 0≤b-1 by omega)]
  have hle : w*m ≤ w*((k+1)*(k+2)) := by
    dsimp [a,b] at hsum
    rw [hs]
    nlinarith only [hsum,mul_nonneg (show 0≤w-1 by omega) (sq_nonneg (k+1))]
  by_contra! hn
  exact (not_lt_of_ge hle) (mul_lt_mul_of_pos_left hn hw)

/-- The divisor `m` is bounded by `(k+1)(k+2)`. Equality is attained
at the prime `p=571`, where `m=30,k=4,u=5,v=24`. -/
theorem bound {p m k u v : ℕ}
    (hp : p.Prime) (hm : m≤p) (hk : 0<k) (hu : 0<u) (hv : 0<v)
    (he : 5*(k*m)+1=p+m) (hs : u+v+1=m) (hd1 : u ∣ k*m) (hd2 : v ∣ k*m) :
    u.Coprime v ∧ m ≤ (k+1)*(k+2) := by
  have hc : u.Coprime v := by
    by_contra hn
    obtain ⟨q,hq,hqu,hqv⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
    have hqM := hqu.trans hd1
    have hqsum := dvd_add hqu hqv
    have hqp : q ∣ p := by
      have h5 : q ∣ 5*(k*m) := dvd_mul_of_dvd_right hqM _
      exact (Nat.dvd_add_iff_left hqsum).mpr ((show p+(u+v)=5*(k*m) by omega) ▸ h5)
    have hqe := ((Nat.dvd_prime hp).mp hqp).resolve_left hq.ne_one
    have hlu := Nat.le_of_dvd hu hqu
    omega
  obtain ⟨w,hw⟩ := hc.mul_dvd_of_dvd_of_dvd hd1 hd2
  have hwm : w*u*v=k*m := by rw [hw]; ring
  have hwp : 0<w := by
    by_contra! hn
    have hw0 : w=0 := by omega
    rw [hw0, Nat.zero_mul, Nat.zero_mul] at hwm
    have hp' := Nat.mul_pos hk (show 0<m by omega)
    omega
  refine ⟨hc, ?_⟩
  exact_mod_cast (weight_bound (by exact_mod_cast hk : 0<(k:ℤ)) (by exact_mod_cast hwp : 0<(w:ℤ))
    (by exact_mod_cast hu : 0<(u:ℤ)) (by exact_mod_cast hv : 0<(v:ℤ))
    (show (m:ℤ)=u+v+1 by exact_mod_cast hs.symm)
    (show (w:ℤ)*u*v=k*m by exact_mod_cast hwm))

/-- Two choices among the fixed divisors of 167076 solve a subprogression
inside every one of the 38 residual classes. The splits of m-1 are
60+719 for m=780 and 7+2372 for m=2380. -/
theorem positive_progressions {n : ℕ} (hn : n%719=205 ∨ n%593=580) :
    SierpinskiFiveCofactor.NormalForm (3341521+20884500*n) := by
  rcases hn with hn | hn
  · let t := n/719
    have he : n=205+719*t := by dsimp [t]; omega
    rw [he]
    exact ⟨60,719,779,by decide,by decide,by decide,by decide,
      Or.inl ⟨19864+69615*t,by ring⟩⟩
  · let t := n/593
    have he : n=580+593*t := by dsimp [t]; omega
    rw [he]
    exact ⟨7,2372,2379,by decide,by decide,by decide,by decide,
      Or.inl ⟨145945+149175*t,by ring⟩⟩

/-- If `N=4+25n` is prime and exceeds 3490719, every viable divisor
`t` in the predecessor search divides 167076. -/
theorem prime_neighbor {N t d k : ℕ} (hN : N.Prime) (hN5 : N%5=4) (ht5 : t%5=1)
    (hlarge : 3490719<N) (hprod : t*d=167076*N) (hk : d+1=5*k)
    (hm : 5*t≤(k+1)*(k+2)) : t ∣ 167076 := by
  by_cases hNt : N ∣ t
  · obtain ⟨b,hb⟩ := hNt
    have hbmod : b%5=4 := by
      rw [hb,Nat.mul_mod,hN5] at ht5
      omega
    have hbd : b*d=167076 := by
      apply Nat.eq_of_mul_eq_mul_left hN.pos
      calc
        _ = t*d := by rw [hb]; ring
        _ = _ := by rw [hprod]; ring
    have hd4 := Nat.mul_le_mul_right d (show 4 ≤ b by omega)
    have hkbound : k+1≤8355 ∧ k+2≤8356 := by omega
    have hmb := hm.trans (Nat.mul_le_mul hkbound.1 hkbound.2)
    have hNt4 := Nat.mul_le_mul_left N (show 4≤b by omega)
    omega
  · have hdiv : t ∣ 167076*N := ⟨d,hprod.symm⟩
    exact (hN.coprime_iff_not_dvd.mpr hNt).symm.dvd_of_dvd_mul_right hdiv

theorem bound_attained :
    Nat.Prime 571 ∧ 5*(4*30)+1=571+(30:ℕ) ∧ 5+24+1=(30:ℕ) ∧
    5 ∣ (4*30:ℕ) ∧ 24 ∣ (4*30:ℕ) ∧ 30=((4:ℕ)+1)*(4+2) := ⟨by norm_num, by decide⟩

#print axioms prime_neighbor
#print axioms positive_progressions
#print axioms construct
#print axioms bound

end SierpinskiPredecessorSplit
