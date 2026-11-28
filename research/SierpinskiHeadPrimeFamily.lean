import SierpinskiHeadComplement
import SierpinskiPrimitiveHead

namespace SierpinskiHeadPrimeFamily

open SierpinskiPrimitiveHead (PrimitiveSum all_divisors_one primitiveSum_iff)

/-- The elementary part of the Fuchs lower-bound family. The head is
`t * B`, and the three displayed denominators split `5 / p`
with first denominator `(p + 4) / 5 + t`. -/
theorem family {p t B j : ℕ} (hp : p.Prime) (hsize : 18001 < p)
    (hr : p % 13923 = 1) (hA : p + 4 = 5 * t * B) (ht : 1 < t) (hB : 1 < B)
    (htprime : ∀ q : ℕ, q.Prime → q ∣ t → q % 4 = 1) (hBsum : PrimitiveSum B)
    (hjcop : j.Coprime (5 * t)) (hjdvd : j ∣ p + (5 * t + 4))
    (hjroot : (2 * j) ^ 2 % (5 * t + 4) = 1) :
    p % 278460 = 1 ∧
    1 < (p + 4) / 5 ∧ ¬ ((p + 4) / 5).Prime ∧
    (∀ d : ℕ, d ∣ (p + 4) / 5 → d % 4 = 1) ∧
    (let s := (B + 1) / j
     let L := (p * j + s) / (5 * t + 4)
     let M := (p + 4) / 5 + t
     let y := t * s * L
     let z := p * t * j * L
     0 < M ∧ 0 < y ∧ 0 < z ∧ 5 * M * y * z = p * (M * y + M * z + y * z)) := by
  have hpodd := hp.eq_two_or_odd.resolve_left (by clear * - hsize; omega : p ≠ 2)
  have hBodd : B % 2 = 1 := by
    apply SierpinskiWeightTwo.divisor_odd (n := p + 4)
    · clear * - hpodd
      omega
    · rw [hA]
      exact Nat.dvd_mul_left B (5 * t)
  have hBprime := (primitiveSum_iff hBodd).mp hBsum
  have hhead : (p + 4) / 5 = t * B := by
    rw [hA, mul_assoc, Nat.mul_div_cancel_left _ (by decide)]
  have htpos : 0 < t := Nat.zero_lt_of_lt ht
  have hBpos : 0 < B := Nat.zero_lt_of_lt hB
  have hdivisors {d : ℕ} (hd : d ∣ t * B) : d % 4 = 1 := by
    refine all_divisors_one (Nat.mul_pos htpos hBpos) ?_ hd
    intro q hq hdvd
    rcases hq.dvd_mul.mp hdvd with hqt | hqB
    · exact htprime q hq hqt
    · exact hBprime q hq hqB
  have hhead4 := hdivisors (dvd_refl (t * B))
  have hp20 : p % 20 = 1 := by
    have hm := congrArg (fun a : ℕ => a % 20) hA
    change (p + 4) % 20 = (5 * t * B) % 20 at hm
    rw [mul_assoc, show 20 = 5 * 4 by decide, Nat.mul_mod_mul_left, hhead4] at hm
    clear * - hm
    omega
  have hcrt := (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 20 13923)).mp
    (show p ≡ 1 [MOD 20] ∧ p ≡ 1 [MOD 13923] from ⟨hp20, hr⟩)
  have htlt : t < t * B := by
    simpa using Nat.mul_lt_mul_of_pos_left hB htpos
  have hcomposite : ¬ (t * B).Prime := by
    intro h
    rcases (Nat.dvd_prime h).mp (Nat.dvd_mul_right t B) with he | he
    · exact (ne_of_gt ht) he
    · exact (ne_of_lt htlt) he
  have hjs : j * ((B + 1) / j) = B + 1 := by
    apply Nat.mul_div_cancel'
    apply hjcop.dvd_of_dvd_mul_left
    rwa [Nat.mul_add_one, ← hA, Nat.add_assoc, Nat.add_comm 4 (5 * t)]
  refine ⟨hcrt, ?_, ?_, ?_, ?_⟩
  · rw [hhead]
    exact ht.trans htlt
  · rwa [hhead]
  · rw [hhead]
    exact fun _ hd => hdivisors hd
  · rw [show (p + 4) / 5 + t = t * (B + 1) by rw [hhead, Nat.mul_add_one]]
    exact SierpinskiHeadComplement.split hp.pos htpos hA hjs.symm hjroot

#print axioms family

end SierpinskiHeadPrimeFamily
