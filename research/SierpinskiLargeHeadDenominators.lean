import SierpinskiPrimeNormalForm
import SierpinskiTypeINecessity
import SierpinskiTypeIILargePrime
import SierpinskiCofactorFiveProgressions

/-! A finite test for whether an actual decomposition has the head prime
in any denominator. The input triple can be in any order. -/

namespace SierpinskiLargeHeadDenominators

open SierpinskiPrimeNormalForm (Decomposition denominators_of_decomposition)

def Carries (p Q : ℕ) : Prop :=
  ∃ x y z : ℕ, 0<x ∧ 0<y ∧ 0<z ∧ Decomposition p x y z ∧ (Q ∣ x ∨ Q ∣ y ∨ Q ∣ z)

private theorem carry_perm {Q x y z u v w : ℕ}
    (hp : [x,y,z].Perm [u,v,w]) (h : Q ∣ x ∨ Q ∣ y ∨ Q ∣ z) :
    Q ∣ u ∨ Q ∣ v ∨ Q ∣ w := by
  have h' : ∃ d ∈ [x,y,z], Q ∣ d := by simpa using h
  obtain ⟨d,hd,hdQ⟩ := h'
  have h'' : ∃ d ∈ [u,v,w], Q ∣ d := ⟨d,hp.mem_iff.mp hd,hdQ⟩
  simpa using h''

/-- The two divisibility conditions are necessary and sufficient for an
actual three-term decomposition to use Q in a denominator. -/
theorem carries_iff {p a Q : ℕ} (hp : p.Prime) (hQ : Q.Prime)
    (hpA : p+4=5*(a*Q)) (hlarge : 200*a^2<Q)
    (hA : ∀ d : ℕ, d ∣ a*Q → d%4=1) :
    Carries p Q ↔ ∃ b : ℕ, 0<b ∧ b ∣ a^2 ∧ 5*b+4 ∣ a*(5*a*Q-8) := by
  have ha : 0<a := Nat.pos_of_mul_pos_right (show 0<a*Q by omega)
  have hQa : Q≤a*Q := by simpa using Nat.mul_le_mul_right Q ha
  have ha2 : a≤a^2 := Nat.le_self_pow (by decide) a
  have hp5 : 5<p := by omega
  constructor
  · rintro ⟨x,y,z,hx,hy,hz,he,hc⟩
    obtain ⟨w,r,s,k,h,hw,hr,hs,hrs,hk,hh,hsum,ht⟩ :=
      denominators_of_decomposition hp hp5 hx hy hz he
    rcases ht with ⟨hprod,hperm⟩ | ⟨hprod,hperm⟩
    · have H := carry_perm hperm hc
      have hc' : Q ∣ w*h*r ∨ Q ∣ w*h*s ∨ Q ∣ p*w*r*s := by tauto
      obtain ⟨hb,_,hd,hf⟩ := SierpinskiTypeINecessity.finite_divisor_condition
        hp hQ hpA hlarge hA hw hr hrs hk hh hprod hsum hc'
      exact ⟨_,hb,hd,hf⟩
    · have H := carry_perm hperm hc
      obtain ⟨h1,h2,h3⟩ := SierpinskiTypeIILargePrime.denominators_avoid_prime
        hp hp5 (by omega) hQ hpA (by omega) hA hr hs hrs hsum hprod
      tauto
  · rintro ⟨b,hb,hbd,hdiv⟩
    obtain ⟨w,h,r,s,k,hw,hh,hr,hk,hrs,hprod,hsum,_,hqs⟩ :=
      SierpinskiTypeINecessity.typeI_of_finite_divisor hp hQ hpA hlarge hA hb hbd hdiv
    have hs := hr.trans_le hrs
    refine ⟨p*w*r*s,w*h*r,w*h*s,by have := hp.pos; positivity,by positivity,by positivity,?_,
      Or.inr (Or.inr (dvd_mul_of_dvd_right hqs _))⟩
    unfold Decomposition
    calc
      _ = (p*w^2*h^2*r*s) * (5*w*r*s) := by ring
      _ = _ := by rw [hprod]
      _ = (p*w^2*h*r*s) * (p*(k*h)+h) := by ring
      _ = _ := by rw [← hsum]; ring

private theorem residue_test {Q T d u : ℕ} (he : T+40=125*Q) (hd : 0<d)
    (table : ∀ i : Fin d, (125*i.val)%d=40%d ↔ i.val=u) :
    d ∣ T ↔ Q%d=u := by
  have hmul := (Nat.mod_modEq Q d).mul_left 125
  have htab := table ⟨Q%d, Nat.mod_lt _ hd⟩
  constructor
  · intro h
    apply htab.mp
    have H := (Nat.modEq_zero_iff_dvd.mpr h).add_right 40
    rw [he, Nat.zero_add] at H
    exact hmul.trans H
  · intro h
    have H : T+40 ≡ 0+40 [MOD d] := by
      rw [he, Nat.zero_add]
      exact hmul.symm.trans (htab.mpr h)
    exact Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_right_cancel' 40 H)

/-- On the cofactor-five progression, the finite test has exactly two
positive prime residue classes. -/
theorem carries_five_iff {p Q : ℕ} (hp : p.Prime) (hQ : Q.Prime)
    (hpQ : p+4=25*Q) (hres : Q%835380=133661) :
    Carries p Q ↔ Q%29=27 ∨ Q%129=119 := by
  have hQl := Nat.mod_le Q 835380
  have hQ4 : Q%4=1 := by omega
  have hQ9 : Q%9=2 := by omega
  have head : ∀ d : ℕ, d ∣ 5*Q → d%4=1 := by
    intro d hd
    by_cases h5 : 5 ∣ d
    · obtain ⟨e,he⟩ := h5
      obtain ⟨t,ht⟩ := hd
      have hqt : Q=e*t := Nat.eq_of_mul_eq_mul_left (by decide : 0<5) (by rw [ht,he]; ring)
      rcases (Nat.dvd_prime hQ).mp (show e ∣ Q from ⟨t,hqt⟩) with h | h <;> omega
    · have cop := ((show Nat.Prime 5 by decide).coprime_iff_not_dvd.mpr h5).symm
      rcases (Nat.dvd_prime hQ).mp (cop.dvd_of_dvd_mul_left hd) with h | h <;> omega
  rw [carries_iff hp hQ (a:=5) (by omega) (by omega) head]
  have he : 5*(5*5*Q-8)+40=125*Q := by omega
  have r9 := residue_test (u:=5) he (by decide : 0<9) (by decide)
  have r29 := residue_test (u:=27) he (by decide : 0<29) (by decide)
  have r129 := residue_test (u:=119) he (by decide : 0<129) (by decide)
  constructor
  · rintro ⟨b,hb,hdiv,hk⟩
    have H : b=1 ∨ b=5 ∨ b=25 := by
      have Hle := Nat.le_of_dvd (by decide : 0<5^2) hdiv
      have table : ∀ i : Fin 26, i.val ∣ 25 → i.val=1 ∨ i.val=5 ∨ i.val=25 := by decide
      exact table ⟨b,by omega⟩ hdiv
    rcases H with rfl | rfl | rfl
    · have h := r9.mp hk
      omega
    · exact Or.inl (r29.mp hk)
    · exact Or.inr (r129.mp hk)
  · rintro (h | h)
    · exact ⟨5,by decide,by decide,r29.mpr h⟩
    · exact ⟨25,by decide,by decide,r129.mpr h⟩

/-- In all fifteen remaining classes, any possible solution has three
denominators coprime to Q. -/
theorem fifteen_avoid {p Q n : ℕ} (hp : p.Prime) (hQ : Q.Prime)
    (hpn : p=3341521+20884500*n) (hqn : Q=133661+835380*n)
    (hn : n%1247 ∈ SierpinskiCofactorFiveProgressions.exceptions) : ¬ Carries p Q := by
  rw [carries_five_iff hp hQ (by omega) (by omega)]
  have ht : ∀ i ∈ SierpinskiCofactorFiveProgressions.exceptions,
      (133661+835380*i)%29≠27 ∧ (133661+835380*i)%129≠119 := by decide
  have H := ht _ hn
  omega

/-- The original prime-pair progression is equivalent to searching the
remaining classes for triples in which Q divides none of the denominators. -/
theorem progression_iff :
    (∀ n : ℕ, (3341521+20884500*n).Prime → (133661+835380*n).Prime →
      SierpinskiEgyptianFractionConjecture.HasSierpinskiDecomposition (3341521+20884500*n)) ↔
    (∀ n : ℕ, (3341521+20884500*n).Prime → (133661+835380*n).Prime →
      n%1247 ∈ SierpinskiCofactorFiveProgressions.exceptions → n%5≠1 →
      ∃ x y z : ℕ, 0<x ∧ 0<y ∧ 0<z ∧ Decomposition (3341521+20884500*n) x y z ∧
        ¬ (133661+835380*n ∣ x ∨ 133661+835380*n ∣ y ∨ 133661+835380*n ∣ z)) := by
  constructor
  · intro allsol n hp hQ hn _
    obtain ⟨x,y,z,hx,hy,hz,he⟩ :=
      (SierpinskiPrimeNormalForm.hasSierpinskiDecomposition_iff_decomposition hp.pos).mp (allsol n hp hQ)
    exact ⟨x,y,z,hx,hy,hz,he,fun h => fifteen_avoid hp hQ rfl rfl hn ⟨x,y,z,hx,hy,hz,he,h⟩⟩
  · intro rest n hp hQ
    by_cases hn : n%1247 ∈ SierpinskiCofactorFiveProgressions.exceptions
    · by_cases h5 : n%5=1
      · exact (SierpinskiPrimeNormalForm.hasSierpinskiDecomposition_iff_normalForm hp (by omega)).mpr
          (SierpinskiCofactorFiveProgressions.normalForm_of_index_one h5)
      · obtain ⟨x,y,z,hx,hy,hz,he,_⟩ := rest n hp hQ hn h5
        exact (SierpinskiPrimeNormalForm.hasSierpinskiDecomposition_iff_decomposition hp.pos).mpr
          ⟨x,y,z,hx,hy,hz,he⟩
    · exact (SierpinskiPrimeNormalForm.hasSierpinskiDecomposition_iff_normalForm hp (by omega)).mpr
        (SierpinskiCofactorFiveProgressions.normalForm_of_outside n hp hn)

#print axioms progression_iff
#print axioms carries_iff
#print axioms carries_five_iff
#print axioms fifteen_avoid

end SierpinskiLargeHeadDenominators
