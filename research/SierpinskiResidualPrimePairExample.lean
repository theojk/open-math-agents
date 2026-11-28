import SierpinskiPureHeadExample
import Mathlib.Tactic

/-! Exact prime certificates for a cofactor-five prime pair that survives all
twelve quotient tests and lies in one of the 38 residual congruence classes. -/

namespace SierpinskiResidualPrimePairExample

set_option maxRecDepth 12000

private theorem prime_5431 : Nat.Prime 5431 := by
  refine SierpinskiPureHeadExample.prime_of_lucas_certificate (3 : ZMod 5431)
    [2, 3, 5, 181] (by decide) ?_ (by decide) (by decide)
  simp only [List.forall_mem_cons]; norm_num

private theorem prime_6907 : Nat.Prime 6907 := by
  refine SierpinskiPureHeadExample.prime_of_lucas_certificate (2 : ZMod 6907)
    [2, 3, 1151] (by decide) ?_ (by decide) (by decide)
  simp only [List.forall_mem_cons]; norm_num

private theorem prime_7127 : Nat.Prime 7127 := by
  refine SierpinskiPureHeadExample.prime_of_lucas_certificate (5 : ZMod 7127)
    [2, 7, 509] (by decide) ?_ (by decide) (by decide)
  simp only [List.forall_mem_cons]; norm_num

private theorem prime_8647 : Nat.Prime 8647 := by
  refine SierpinskiPureHeadExample.prime_of_lucas_certificate (3 : ZMod 8647)
    [2, 3, 11, 131] (by decide) ?_ (by decide) (by decide)
  simp only [List.forall_mem_cons]; norm_num

private theorem prime_10111 : Nat.Prime 10111 := by
  refine SierpinskiPureHeadExample.prime_of_lucas_certificate (12 : ZMod 10111)
    [2, 3, 5, 337] (by decide) ?_ (by decide) (by decide)
  simp only [List.forall_mem_cons]; norm_num

private theorem prime_10457 : Nat.Prime 10457 := by
  refine SierpinskiPureHeadExample.prime_of_lucas_certificate (3 : ZMod 10457)
    [2, 2, 2, 1307] (by decide) ?_ (by decide) (by decide)
  simp only [List.forall_mem_cons]; norm_num

private theorem prime_24691 : Nat.Prime 24691 := by
  refine SierpinskiPureHeadExample.prime_of_lucas_certificate (2 : ZMod 24691)
    [2, 3, 5, 823] (by decide) ?_ (by decide) (by decide)
  simp only [List.forall_mem_cons]; norm_num

private theorem prime_34589 : Nat.Prime 34589 := by
  refine SierpinskiPureHeadExample.prime_of_lucas_certificate (2 : ZMod 34589)
    [2, 2, 8647] (by decide) ?_ (by decide) (by decide)
  simp only [List.forall_mem_cons, prime_8647]; norm_num

private theorem prime_51349 : Nat.Prime 51349 := by
  refine SierpinskiPureHeadExample.prime_of_lucas_certificate (10 : ZMod 51349)
    [2, 2, 3, 11, 389] (by decide) ?_ (by decide) (by decide)
  simp only [List.forall_mem_cons]; norm_num

private theorem prime_77587 : Nat.Prime 77587 := by
  refine SierpinskiPureHeadExample.prime_of_lucas_certificate (2 : ZMod 77587)
    [2, 3, 67, 193] (by decide) ?_ (by decide) (by decide)
  simp only [List.forall_mem_cons]; norm_num

private theorem prime_77863 : Nat.Prime 77863 := by
  refine SierpinskiPureHeadExample.prime_of_lucas_certificate (5 : ZMod 77863)
    [2, 3, 19, 683] (by decide) ?_ (by decide) (by decide)
  simp only [List.forall_mem_cons]; norm_num

private theorem prime_331537 : Nat.Prime 331537 := by
  refine SierpinskiPureHeadExample.prime_of_lucas_certificate (5 : ZMod 331537)
    [2, 2, 2, 2, 3, 6907] (by decide) ?_ (by decide) (by decide)
  simp only [List.forall_mem_cons, prime_6907]; norm_num

private theorem prime_637423 : Nat.Prime 637423 := by
  refine SierpinskiPureHeadExample.prime_of_lucas_certificate (3 : ZMod 637423)
    [2, 3, 23, 31, 149] (by decide) ?_ (by decide) (by decide)
  simp only [List.forall_mem_cons]; norm_num

private theorem prime_800669 : Nat.Prime 800669 := by
  refine SierpinskiPureHeadExample.prime_of_lucas_certificate (2 : ZMod 800669)
    [2, 2, 11, 31, 587] (by decide) ?_ (by decide) (by decide)
  simp only [List.forall_mem_cons]; norm_num

private theorem prime_908003 : Nat.Prime 908003 := by
  refine SierpinskiPureHeadExample.prime_of_lucas_certificate (2 : ZMod 908003)
    [2, 107, 4243] (by decide) ?_ (by decide) (by decide)
  simp only [List.forall_mem_cons]; norm_num

private theorem prime_2121193 : Nat.Prime 2121193 := by
  refine SierpinskiPureHeadExample.prime_of_lucas_certificate (5 : ZMod 2121193)
    [2, 2, 2, 3, 3, 17, 1733] (by decide) ?_ (by decide) (by decide)
  simp only [List.forall_mem_cons]; norm_num

private theorem prime_3315371 : Nat.Prime 3315371 := by
  refine SierpinskiPureHeadExample.prime_of_lucas_certificate (2 : ZMod 3315371)
    [2, 5, 331537] (by decide) ?_ (by decide) (by decide)
  simp only [List.forall_mem_cons, prime_331537]; norm_num

private theorem prime_8757121 : Nat.Prime 8757121 := by
  refine SierpinskiPureHeadExample.prime_of_lucas_certificate (11 : ZMod 8757121)
    [2, 2, 2, 2, 2, 2, 2, 3, 5, 4561] (by decide) ?_ (by decide) (by decide)
  simp only [List.forall_mem_cons]; norm_num

private theorem prime_9450403 : Nat.Prime 9450403 := by
  refine SierpinskiPureHeadExample.prime_of_lucas_certificate (2 : ZMod 9450403)
    [2, 3, 13, 17, 7127] (by decide) ?_ (by decide) (by decide)
  simp only [List.forall_mem_cons, prime_7127]; norm_num

private theorem prime_30366571 : Nat.Prime 30366571 := by
  refine SierpinskiPureHeadExample.prime_of_lucas_certificate (2 : ZMod 30366571)
    [2, 3, 5, 13, 77863] (by decide) ?_ (by decide) (by decide)
  simp only [List.forall_mem_cons, prime_77863]; norm_num

private theorem prime_95613451 : Nat.Prime 95613451 := by
  refine SierpinskiPureHeadExample.prime_of_lucas_certificate (2 : ZMod 95613451)
    [2, 3, 5, 5, 637423] (by decide) ?_ (by decide) (by decide)
  simp only [List.forall_mem_cons, prime_637423]; norm_num

private theorem prime_205553003 : Nat.Prime 205553003 := by
  refine SierpinskiPureHeadExample.prime_of_lucas_certificate (2 : ZMod 205553003)
    [2, 31, 3315371] (by decide) ?_ (by decide) (by decide)
  simp only [List.forall_mem_cons, prime_3315371]; norm_num

private theorem prime_250654291 : Nat.Prime 250654291 := by
  refine SierpinskiPureHeadExample.prime_of_lucas_certificate (2 : ZMod 250654291)
    [2, 3, 5, 17, 47, 10457] (by decide) ?_ (by decide) (by decide)
  simp only [List.forall_mem_cons, prime_10457]; norm_num

private theorem prime_293278861 : Nat.Prime 293278861 := by
  refine SierpinskiPureHeadExample.prime_of_lucas_certificate (13 : ZMod 293278861)
    [2, 2, 3, 3, 3, 5, 7, 77587] (by decide) ?_ (by decide) (by decide)
  simp only [List.forall_mem_cons, prime_77587]; norm_num

private theorem prime_561163507 : Nat.Prime 561163507 := by
  refine SierpinskiPureHeadExample.prime_of_lucas_certificate (2 : ZMod 561163507)
    [2, 3, 17, 1013, 5431] (by decide) ?_ (by decide) (by decide)
  simp only [List.forall_mem_cons, prime_5431]; norm_num

private theorem prime_611913517 : Nat.Prime 611913517 := by
  refine SierpinskiPureHeadExample.prime_of_lucas_certificate (2 : ZMod 611913517)
    [2, 2, 3, 83, 557, 1103] (by decide) ?_ (by decide) (by decide)
  simp only [List.forall_mem_cons]; norm_num

private theorem prime_1154979817 : Nat.Prime 1154979817 := by
  refine SierpinskiPureHeadExample.prime_of_lucas_certificate (5 : ZMod 1154979817)
    [2, 2, 2, 3, 53, 908003] (by decide) ?_ (by decide) (by decide)
  simp only [List.forall_mem_cons, prime_908003]; norm_num

private theorem prime_1182645007 : Nat.Prime 1182645007 := by
  refine SierpinskiPureHeadExample.prime_of_lucas_certificate (5 : ZMod 1182645007)
    [2, 3, 19, 67, 67, 2311] (by decide) ?_ (by decide) (by decide)
  simp only [List.forall_mem_cons]; norm_num

private theorem prime_2496507011 : Nat.Prime 2496507011 := by
  refine SierpinskiPureHeadExample.prime_of_lucas_certificate (2 : ZMod 2496507011)
    [2, 5, 10111, 24691] (by decide) ?_ (by decide) (by decide)
  simp only [List.forall_mem_cons, prime_10111, prime_24691]; norm_num

private theorem prime_2850883393 : Nat.Prime 2850883393 := by
  refine SierpinskiPureHeadExample.prime_of_lucas_certificate (5 : ZMod 2850883393)
    [2, 2, 2, 2, 2, 2, 3, 7, 2121193] (by decide) ?_ (by decide) (by decide)
  simp only [List.forall_mem_cons, prime_2121193]; norm_num

private theorem prime_447579861373 : Nat.Prime 447579861373 := by
  refine SierpinskiPureHeadExample.prime_of_lucas_certificate (5 : ZMod 447579861373)
    [2, 2, 3, 3, 7, 34589, 51349] (by decide) ?_ (by decide) (by decide)
  simp only [List.forall_mem_cons, prime_34589, prime_51349]; norm_num

private theorem prime_5411111749741 : Nat.Prime 5411111749741 := by
  refine SierpinskiPureHeadExample.prime_of_lucas_certificate (7 : ZMod 5411111749741)
    [2, 2, 3, 3, 5, 3181, 9450403] (by decide) ?_ (by decide) (by decide)
  simp only [List.forall_mem_cons, prime_9450403]; norm_num

private theorem prime_380113065492310819 : Nat.Prime 380113065492310819 := by
  refine SierpinskiPureHeadExample.prime_of_lucas_certificate (2 : ZMod 380113065492310819)
    [2, 3, 3, 47, 800669, 561163507] (by decide) ?_ (by decide) (by decide)
  simp only [List.forall_mem_cons, prime_800669, prime_561163507]; norm_num

private theorem prime_5625673369286200121 : Nat.Prime 5625673369286200121 := by
  refine SierpinskiPureHeadExample.prime_of_lucas_certificate (7 : ZMod 5625673369286200121)
    [2, 2, 2, 5, 11, 3019, 3581, 1182645007] (by decide) ?_ (by decide) (by decide)
  simp only [List.forall_mem_cons, prime_1182645007]; norm_num

private theorem prime_9376122282143666869 : Nat.Prime 9376122282143666869 := by
  refine SierpinskiPureHeadExample.prime_of_lucas_certificate (6 : ZMod 9376122282143666869)
    [2, 2, 3, 3, 7, 13, 17, 19, 23, 29, 53, 250654291] (by decide) ?_ (by decide) (by decide)
  simp only [List.forall_mem_cons, prime_250654291]; norm_num

private theorem prime_11720152852679583581 : Nat.Prime 11720152852679583581 := by
  refine SierpinskiPureHeadExample.prime_of_lucas_certificate (2 : ZMod 11720152852679583581)
    [2, 2, 5, 205553003, 2850883393] (by decide) ?_ (by decide) (by decide)
  simp only [List.forall_mem_cons, prime_205553003, prime_2850883393]; norm_num

private theorem prime_23440305705359167171 : Nat.Prime 23440305705359167171 := by
  refine SierpinskiPureHeadExample.prime_of_lucas_certificate (3 : ZMod 23440305705359167171)
    [2, 3, 3, 5, 7, 13, 17, 19, 23, 29, 53, 250654291] (by decide) ?_ (by decide) (by decide)
  simp only [List.forall_mem_cons, prime_250654291]; norm_num

private theorem prime_112513467385724002417 : Nat.Prime 112513467385724002417 := by
  refine SierpinskiPureHeadExample.prime_of_lucas_certificate (15 : ZMod 112513467385724002417)
    [2, 2, 2, 2, 3, 3, 3, 7, 13, 17, 19, 23, 29, 53, 250654291] (by decide) ?_ (by decide) (by decide)
  simp only [List.forall_mem_cons, prime_250654291]; norm_num

private theorem prime_126577650808939502719 : Nat.Prime 126577650808939502719 := by
  refine SierpinskiPureHeadExample.prime_of_lucas_certificate (3 : ZMod 126577650808939502719)
    [2, 3, 3, 3, 3, 3, 7, 13, 17, 19, 23, 29, 53, 250654291] (by decide) ?_ (by decide) (by decide)
  simp only [List.forall_mem_cons, prime_250654291]; norm_num

private theorem prime_133944604030623812401 : Nat.Prime 133944604030623812401 := by
  refine SierpinskiPureHeadExample.prime_of_lucas_certificate (11 : ZMod 133944604030623812401)
    [2, 2, 2, 2, 3, 3, 5, 5, 13, 17, 19, 23, 29, 53, 250654291] (by decide) ?_ (by decide) (by decide)
  simp only [List.forall_mem_cons, prime_250654291]; norm_num

private theorem prime_140641834232155003021 : Nat.Prime 140641834232155003021 := by
  refine SierpinskiPureHeadExample.prime_of_lucas_certificate (30 : ZMod 140641834232155003021)
    [2, 2, 3, 3, 3, 5, 7, 13, 17, 19, 23, 29, 53, 250654291] (by decide) ?_ (by decide) (by decide)
  simp only [List.forall_mem_cons, prime_250654291]; norm_num

private theorem prime_8221166058264741000911848069692651341 : Nat.Prime 8221166058264741000911848069692651341 := by
  refine SierpinskiPureHeadExample.prime_of_lucas_certificate (2 : ZMod 8221166058264741000911848069692651341)
    [2, 2, 5, 30366571, 1154979817, 11720152852679583581] (by decide) ?_ (by decide) (by decide)
  simp only [List.forall_mem_cons, prime_30366571, prime_1154979817, prime_11720152852679583581]; norm_num

private theorem prime_941910739818331754675900307413358053641 : Nat.Prime 941910739818331754675900307413358053641 := by
  refine SierpinskiPureHeadExample.prime_of_lucas_certificate (47 : ZMod 941910739818331754675900307413358053641)
    [2, 2, 2, 3, 3, 5, 11, 13, 17, 19, 23, 29, 53, 1193, 8757121, 250654291, 611913517] (by decide) ?_ (by decide) (by decide)
  simp only [List.forall_mem_cons, prime_8757121, prime_250654291, prime_611913517]; norm_num

private theorem divisors_one {m n : ℕ} (hm : 1 < m) (qs : List ℕ) (hprod : n=qs.prod)
    (hprime : ∀ q ∈ qs, Nat.Prime q) (hres : ∀ q ∈ qs, q%m=1) :
    ∀ d : ℕ, 0<d → d ∣ n → d%m=1 := by
  subst n
  induction qs with
  | nil =>
    intro d _ hd
    have : d = 1 := Nat.dvd_one.mp (by simpa using hd)
    simpa [this] using Nat.mod_eq_of_lt hm
  | cons q qs ih =>
    intro d _ hd
    obtain ⟨a,b,ha,hb,hab⟩ := Nat.dvd_mul.mp (show d ∣ q*qs.prod by simpa using hd)
    have hqs : 0 < qs.prod := List.prod_pos (fun b hh => (hprime b (List.mem_cons_of_mem _ hh)).pos)
    have hbr := ih (fun b hh => hprime b (List.mem_cons_of_mem _ hh))
      (fun b hh => hres b (List.mem_cons_of_mem _ hh)) b (Nat.pos_of_dvd_of_pos hb hqs) hb
    rcases (Nat.dvd_prime (hprime q (by simp))).mp ha with rfl | rfl
    · simpa [← hab] using hbr
    · rw [← hab,Nat.mul_mod,hres a (by simp),hbr,Nat.one_mul,Nat.mod_eq_of_lt hm]

abbrev p : ℕ := 140641834232155003021
abbrev Q : ℕ := 5625673369286200121
abbrev n : ℕ := 6734268679267

theorem prime_pair : p.Prime ∧ Q.Prime ∧ p=3341521+20884500*n ∧ Q=133661+835380*n ∧
    n%544939=252446 ∧ n%5≠1 ∧ n%125≠78 ∧ n%15125≠7492 ∧ n%11875≠7199 ∧
    n%95≠80 ∧ n%2123≠1761 := ⟨prime_140641834232155003021,prime_5625673369286200121,by decide⟩

/-- Every positive divisor of each displayed quotient passes its residue test. -/
theorem twelve_quotients :
    (∀ d : ℕ, 0<d → d ∣ ((p+4)/5) → d%4=1) ∧
    (∀ d : ℕ, 0<d → d ∣ ((4*p+1)/5) → d%4=1) ∧
    (∀ d : ℕ, 0<d → d ∣ ((p+9)/10) → d%9=1) ∧
    (∀ d : ℕ, 0<d → d ∣ ((9*p+1)/10) → d%9=1) ∧
    (∀ d : ℕ, 0<d → d ∣ ((p+14)/15) → d%7=1) ∧
    (∀ d : ℕ, 0<d → d ∣ ((14*p+1)/15) → d%7=1) ∧
    (∀ d : ℕ, 0<d → d ∣ ((5*p+1)/6) → d%5=1) ∧
    (∀ d : ℕ, 0<d → d ∣ ((20*p+1)/21) → d%5=1) ∧
    (∀ d : ℕ, 0<d → d ∣ ((p+5)/6) → d%5=1) ∧
    (∀ d : ℕ, 0<d → d ∣ ((p+20)/21) → d%5=1) ∧
    (∀ d : ℕ, 0<d → d ∣ ((p^2+5)/6) → d%5=1) ∧
    (∀ d : ℕ, 0<d → d ∣ ((p^2+20)/21) → d%5=1) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · apply divisors_one (by decide) [5, 5625673369286200121] (by decide) ?_ (by decide)
    simp only [List.forall_mem_cons, prime_5625673369286200121]; norm_num
  · apply divisors_one (by decide) [112513467385724002417] (by decide) ?_ (by decide)
    simp only [List.forall_mem_cons, prime_112513467385724002417]; norm_num
  · apply divisors_one (by decide) [37, 380113065492310819] (by decide) ?_ (by decide)
    simp only [List.forall_mem_cons, prime_380113065492310819]; norm_num
  · apply divisors_one (by decide) [126577650808939502719] (by decide) ?_ (by decide)
    simp only [List.forall_mem_cons, prime_126577650808939502719]; norm_num
  · apply divisors_one (by decide) [9376122282143666869] (by decide) ?_ (by decide)
    simp only [List.forall_mem_cons, prime_9376122282143666869]; norm_num
  · apply divisors_one (by decide) [293278861, 447579861373] (by decide) ?_ (by decide)
    simp only [List.forall_mem_cons, prime_293278861, prime_447579861373]; norm_num
  · apply divisors_one (by decide) [491, 95613451, 2496507011] (by decide) ?_ (by decide)
    simp only [List.forall_mem_cons, prime_95613451, prime_2496507011]; norm_num
  · apply divisors_one (by decide) [133944604030623812401] (by decide) ?_ (by decide)
    simp only [List.forall_mem_cons, prime_133944604030623812401]; norm_num
  · apply divisors_one (by decide) [23440305705359167171] (by decide) ?_ (by decide)
    simp only [List.forall_mem_cons, prime_23440305705359167171]; norm_num
  · apply divisors_one (by decide) [251, 4931, 5411111749741] (by decide) ?_ (by decide)
    simp only [List.forall_mem_cons, prime_5411111749741]; norm_num
  · apply divisors_one (by decide) [401, 8221166058264741000911848069692651341] (by decide) ?_ (by decide)
    simp only [List.forall_mem_cons, prime_8221166058264741000911848069692651341]; norm_num
  · apply divisors_one (by decide) [941910739818331754675900307413358053641] (by decide) ?_ (by decide)
    simp only [List.forall_mem_cons, prime_941910739818331754675900307413358053641]; norm_num

/-- This completion uses the factor 53 of `4 + 25*n`. -/
theorem predecessor_witness :
    let t : ℕ := 32436
    let u : ℕ := 27045
    let v : ℕ := 135134
    let M := 28128366846431033040
    let x := M
    let y := p*(M/u)
    let z := p*(M/v)
    t ∣ (p-1)/5 ∧ 53 ∣ t ∧ 53 ∣ 4+25*n ∧ u+v+1=5*t ∧ u ∣ M ∧ v ∣ M ∧
      0<x ∧ 0<y ∧ 0<z ∧ ¬ Q ∣ x*y*z ∧ 5*x*y*z=p*(x*y+x*z+y*z) := by decide

#print axioms prime_pair
#print axioms twelve_quotients
#print axioms predecessor_witness

end SierpinskiResidualPrimePairExample
