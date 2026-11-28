import SierpinskiCrossModulus
import SierpinskiPrimeNormalForm

/-! A failure on the cofactor-five progression would force a small prime
factor of `4+25*n`. In particular the progression is solved when that
third linear form is prime. -/

namespace SierpinskiPrimeNeighborCover

open SierpinskiCrossModulus (exceptions38 restrictions38)
open SierpinskiFiveCofactor (NormalForm)

private theorem two_classes {n : ℕ}
    (hn : n%114=93 ∨ n%1311=55) :
    NormalForm (3341521+20884500*n) := by
  rcases hn with h | h
  · let t := n/114
    have he : n=93+114*t := by dsimp [t]; omega
    rw [he]
    exact ⟨8,6948577+8502975*t,1539,by decide,by positivity,by decide,
      ⟨4515+5525*t,by ring⟩, Or.inl ⟨7,by ring⟩⟩
  · let t := n/1311
    have he : n=55+1311*t := by dsimp [t]; omega
    rw [he]
    exact ⟨1863,338296903+8040377800*t,51974,by decide,by positivity,by decide,
      ⟨6509+154700*t,by ring⟩, Or.inr ⟨19,by ring⟩⟩

def smallPrimes : List ℕ := [2,3,19,23]

/-- A prime counterexample on this progression would force at least one of
four fixed primes to divide `4+25*n`. No primality assumption on the head
cofactor Q is needed. -/
theorem small_factor_of_failure {n : ℕ} (hp : (3341521+20884500*n).Prime)
    (hf : ¬ NormalForm (3341521+20884500*n)) :
    ∃ q ∈ smallPrimes, q ∣ 4+25*n := by
  have h38 := (restrictions38 hp hf).2
  have tab : ∀ j ∈ exceptions38, j∈[44192,525766] ∨ 19 ∣ 25*j+4 ∨ 23 ∣ 25*j+4 := by decide
  have pass {q : ℕ} (hq : q∣544939) (h : q∣25*(n%544939)+4) : q ∣ 4+25*n := by
    have H := Nat.mod_add_div n 544939
    have H' := dvd_add h (dvd_mul_of_dvd_left hq (25*(n/544939)))
    rwa [show 25*(n%544939)+4+544939*(25*(n/544939))=4+25*n by omega] at H'
  rcases tab _ h38 with h | h | h
  · let v := n%3269634
    have H6 : v/544939 < 6 := by
      have H := Nat.mod_lt n (by decide : 0<3269634)
      dsimp [v]; omega
    have tab6 : ∀ j ∈ [44192,525766], ∀ t : Fin 6,
        let w := j+544939*t.val
        w%114=93 ∨ w%1311=55 ∨ w%2=0 ∨ w%3=2 := by decide
    have H := tab6 _ h ⟨v/544939,H6⟩
    have he := Nat.mod_add_div v 544939
    change (n%3269634)%544939 + 544939*(v/544939) = v at he
    rw [Nat.mod_mod_of_dvd n (by decide : 544939 ∣ 3269634)] at he
    dsimp only at H
    rw [he] at H
    dsimp only [v] at H
    rw [Nat.mod_mod_of_dvd n (by decide : 114 ∣ 3269634),
      Nat.mod_mod_of_dvd n (by decide : 1311 ∣ 3269634),
      Nat.mod_mod_of_dvd n (by decide : 2 ∣ 3269634),
      Nat.mod_mod_of_dvd n (by decide : 3 ∣ 3269634)] at H
    rcases H with H | H | H | H
    · exact (hf (two_classes (Or.inl H))).elim
    · exact (hf (two_classes (Or.inr H))).elim
    · exact ⟨2,by decide,by clear * - H; omega⟩
    · exact ⟨3,by decide,by clear * - H; omega⟩
  · exact ⟨19,by decide,pass (by decide) h⟩
  · exact ⟨23,by decide,pass (by decide) h⟩

/-- A third prime, `4+25*n`, suffices for the normal form at p. -/
theorem normalForm_of_prime_neighbor {n : ℕ} (hp : (3341521+20884500*n).Prime)
    (hN : (4+25*n).Prime) : NormalForm (3341521+20884500*n) := by
  by_contra hf
  obtain ⟨q,hq,hd⟩ := small_factor_of_failure hp hf
  have hb : ∀ d ∈ smallPrimes, 1<d ∧ d≤43 := by decide
  have H := hb _ hq
  have he := ((Nat.dvd_prime hN).mp hd).resolve_left (by omega)
  have hn : n≤1 := by omega
  have ht := (restrictions38 hp hf).2
  have allLarge : ∀ i∈exceptions38, 1 < i := by decide
  have hl := allLarge _ ht
  omega

/-- On the cofactor-five progression, avoiding all four small factors
gives a solution of the official rational three-unit-fraction problem. -/
theorem decomposition_of_coprime_neighbor {n : ℕ} (hp : (3341521+20884500*n).Prime)
    (hcop : (4+25*n).Coprime 2622) :
    SierpinskiEgyptianFractionConjecture.HasSierpinskiDecomposition (3341521+20884500*n) := by
  apply (SierpinskiPrimeNormalForm.hasSierpinskiDecomposition_iff_normalForm hp (by omega)).mpr
  by_contra hf
  obtain ⟨q,hq,hdiv⟩ := small_factor_of_failure hp hf
  have ht : ∀ r ∈ smallPrimes, r ∣ 2622 ∧ 1<r := by decide
  obtain ⟨hsmall,hgt⟩ := ht _ hq
  have H : q ∣ (4+25*n).gcd 2622 := Nat.dvd_gcd hdiv hsmall
  rw [hcop.gcd_eq_one] at H
  exact (Nat.ne_of_gt hgt) (Nat.dvd_one.mp H)

/-- This solves the entire subcase in which the neighboring form is prime. -/
theorem decomposition_of_prime_neighbor {n : ℕ} (hp : (3341521+20884500*n).Prime)
    (hN : (4+25*n).Prime) :
    SierpinskiEgyptianFractionConjecture.HasSierpinskiDecomposition (3341521+20884500*n) :=
  (SierpinskiPrimeNormalForm.hasSierpinskiDecomposition_iff_normalForm hp (by omega)).mpr
    (normalForm_of_prime_neighbor hp hN)

#print axioms decomposition_of_coprime_neighbor
#print axioms decomposition_of_prime_neighbor
#print axioms small_factor_of_failure
#print axioms normalForm_of_prime_neighbor

end SierpinskiPrimeNeighborCover
