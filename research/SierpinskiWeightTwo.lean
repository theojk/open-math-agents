import SierpinskiVariableOffset
import SierpinskiQuadraticDivisor
import SierpinskiFiveCofactor
import Mathlib.Data.Nat.Factorization.Induction

/-! The linear and quadratic divisor tests with weight two. -/

namespace SierpinskiWeightTwo

open SierpinskiFiveCofactor (NormalForm)

/-- Every divisor of an odd natural number is odd. -/
theorem divisor_odd {n d : ℕ} (hn : n % 2 = 1) (hd : d ∣ n) : d % 2 = 1 := by
  by_contra h
  have h₂ : 2 ∣ d := by omega
  exact (by omega : ¬ 2 ∣ n) (h₂.trans hd)

/-- For either odd target, residue 4 modulo 5 gives residue 9 modulo 10. -/
theorem divisor_mod_ten {n d : ℕ} (hn : n % 2 = 1) (hd : d ∣ n)
    (hf : d % 5 = 4) : d % 10 = 9 := by
  have := divisor_odd hn hd
  omega

/-- A linear divisor gives Type II with `r = 1` and `w = 2`. -/
theorem typeII_of_linearDivisor {p f : ℕ} (hp : p % 10 = 1)
    (hd : f ∣ p + 10) (hf : f % 5 = 4) :
    ∃ s k h : ℕ, 0 < s ∧ 0 < k ∧ 0 < h ∧
      1 + s = k * h ∧ 5 * s * 2 = p + k := by
  have hf₁₀ := divisor_mod_ten (by omega) hd hf
  have hdiv : 10 ∣ f + 1 := by omega
  simpa using (SierpinskiVariableOffset.typeII_iff_fixedDivisor
    (p := p) (r := 1) (w := 2) (by omega) (by decide) (by decide)).2
    ⟨f, by omega, by simpa using hd, by simpa using hdiv⟩

/-- A quadratic divisor gives Type I with `h = 1` and `w = 2`. -/
theorem typeI_of_quadraticDivisor {p f : ℕ} (hp : p % 10 = 1)
    (hd : f ∣ p ^ 2 + 10) (hf : f % 5 = 4) :
    ∃ r s k : ℕ, 0 < r ∧ 0 < s ∧ 0 < k ∧
      r + s = k ∧ 5 * r * s * 2 = p * k + 1 := by
  have hodd : (p ^ 2 + 10) % 2 = 1 := by
    have hp₂ : p % 2 = 1 := by omega
    rw [Nat.add_mod, pow_two, Nat.mul_mod, hp₂]
  have hf₁₀ := divisor_mod_ten hodd hd hf
  have hdiv : 10 ∣ p + f := by omega
  have hcop : f.Coprime 10 := by
    unfold Nat.Coprime
    rw [Nat.gcd_comm, Nat.gcd_rec 10 f, hf₁₀]
    decide
  simpa using SierpinskiQuadraticDivisor.typeI_of_quadraticDivisor
    (p := p) (h := 1) (w := 2) (f := f)
    (by omega) (by decide) (by decide) (by omega)
    (by simpa using hdiv) (by simpa using hd) (by simpa using hcop)

/-- Either weight-two test yields the same normal form for the decomposition. -/
theorem normalForm_of_divisor {p f : ℕ} (hp : p % 10 = 1) (hf : f % 5 = 4)
    (hd : f ∣ p + 10 ∨ f ∣ p ^ 2 + 10) : NormalForm p := by
  rcases hd with hd | hd
  · obtain ⟨s, k, h, hs, hk, _, hsum, he⟩ := typeII_of_linearDivisor hp hd hf
    exact ⟨1, s, k, by decide, hs, hk, ⟨h, hsum⟩, Or.inl ⟨2, by simpa using he.symm⟩⟩
  · obtain ⟨r, s, k, hr, hs, hk, hsum, he⟩ := typeI_of_quadraticDivisor hp hd hf
    exact ⟨r, s, k, hr, hs, hk, hsum.symm ▸ dvd_refl k, Or.inr ⟨2, he.symm⟩⟩

private theorem residue_one_of_prime_divisors (n : ℕ) (hn : n ≠ 0)
    (h : ∀ q : ℕ, q.Prime → q ∣ n → q % 5 = 1) : n % 5 = 1 := by
  induction n using induction_on_primes with
  | zero => exact (hn rfl).elim
  | one => rfl
  | prime_mul q a hq ih =>
    have hq₁ := h q hq (dvd_mul_right q a)
    have ha₁ := ih (right_ne_zero_of_mul hn)
      (fun r hr hd => h r hr (dvd_mul_of_dvd_right hd q))
    rw [Nat.mul_mod, hq₁, ha₁]

private theorem exists_prime_divisor_not_one {n : ℕ} (hn : n ≠ 0) (h : n % 5 ≠ 1) :
    ∃ q : ℕ, q.Prime ∧ q ∣ n ∧ q % 5 ≠ 1 := by
  by_contra! hex
  exact h (residue_one_of_prime_divisors n hn hex)

/-- For `n ≡ 1 (mod 5)`, the absence of a divisor of residue 4 means that
all prime factors have residue 1, with the possible exception of one prime
of residue 2 and one of residue 3, counted with multiplicity. -/
theorem no_divisor_mod_four_iff {n : ℕ} (hn : n % 5 = 1) :
    (∀ d : ℕ, d ∣ n → d % 5 ≠ 4) ↔
      (∀ d : ℕ, d ∣ n → d % 5 = 1) ∨
      ∃ m q r : ℕ, n = m * q * r ∧ (∀ d : ℕ, d ∣ m → d % 5 = 1) ∧
        q.Prime ∧ r.Prime ∧ q % 5 = 2 ∧ r % 5 = 3 := by
  constructor
  · intro h
    have residue {d : ℕ} (hd : d ∣ n) (h₁ : d % 5 ≠ 1) : d % 5 = 2 ∨ d % 5 = 3 := by
      have h₀ : d % 5 ≠ 0 := by
        intro hz
        have := Nat.mod_eq_zero_of_dvd ((Nat.dvd_of_mod_eq_zero hz).trans hd)
        omega
      have := h d hd
      omega
    by_cases hall : ∀ q : ℕ, q.Prime → q ∣ n → q % 5 = 1
    · refine Or.inl (fun d hd => residue_one_of_prime_divisors d ?_ ?_)
      · rintro rfl
        simp at hd
        omega
      · exact fun q hq hqd => hall q hq (hqd.trans hd)
    push Not at hall
    obtain ⟨q, hq, hqn, hq₁⟩ := hall
    have hq₂₃ := residue hqn hq₁
    obtain ⟨a, ha⟩ := hqn
    have ha₁ : a % 5 ≠ 1 := by
      intro h₁
      rw [ha, Nat.mul_mod, h₁, mul_one, Nat.mod_mod] at hn
      exact hq₁ hn
    obtain ⟨r, hr, hra, hr₁⟩ := exists_prime_divisor_not_one (n := a)
      (by intro he; simp [he] at ha; omega) ha₁
    have hrn : r ∣ n := ha.symm ▸ dvd_mul_of_dvd_right hra q
    have hr₂₃ := residue hrn hr₁
    obtain ⟨m, hm⟩ := hra
    have he : n = m * (q * r) := by rw [ha, hm]; ring1
    have hqr : (q * r) % 5 ≠ 4 := h _ (he.symm ▸ dvd_mul_left (q * r) m)
    have opposite : (q % 5 = 2 ∧ r % 5 = 3) ∨ (q % 5 = 3 ∧ r % 5 = 2) := by
      rw [Nat.mul_mod] at hqr
      rcases hq₂₃ with hq₂ | hq₃ <;> rcases hr₂₃ with hr₂ | hr₃ <;> simp_all
    have hm₁ (e : ℕ) (hem : e ∣ m) : e % 5 = 1 := by
      by_contra hne
      have hen : e ∣ n := he.symm ▸ dvd_mul_of_dvd_left hem (q * r)
      have heq : e * q ∣ n := by
        rw [he, ← mul_assoc]
        exact dvd_mul_of_dvd_left (Nat.mul_dvd_mul_right hem q) r
      have her : e * r ∣ n := by
        rw [he, mul_comm q r, ← mul_assoc]
        exact dvd_mul_of_dvd_left (Nat.mul_dvd_mul_right hem r) q
      have h₁ := h _ heq
      have h₂ := h _ her
      rw [Nat.mul_mod] at h₁ h₂
      rcases residue hen hne with he₂ | he₃ <;> rcases opposite with hqr | hrq <;>
        simp_all
    rcases opposite with ⟨hq₂, hr₃⟩ | ⟨hq₃, hr₂⟩
    · exact Or.inr ⟨m, q, r, by simpa only [mul_assoc] using he, hm₁, hq, hr, hq₂, hr₃⟩
    · exact Or.inr ⟨m, r, q, by simpa only [mul_assoc, mul_comm r q] using he,
        hm₁, hr, hq, hr₂, hq₃⟩
  · rintro (hall | ⟨m, q, r, rfl, hm, hq, hr, hq₂, hr₃⟩) d hd
    · rw [hall d hd]
      decide
    · obtain ⟨a, c, hac, hc, rfl⟩ := Nat.dvd_mul.mp hd
      obtain ⟨b, e, hb, he, rfl⟩ := Nat.dvd_mul.mp hac
      have hb₁ := hm b hb
      have he' := (Nat.dvd_prime hq).mp he
      have hc' := (Nat.dvd_prime hr).mp hc
      rcases he' with rfl | rfl <;> rcases hc' with rfl | rfl <;>
        simp only [Nat.mul_mod, Nat.mod_mod, hb₁, hq₂, hr₃] <;> decide

/-- The distinguished CRT divisor yields a weight-two normal form. -/
theorem normalForm_of_dvd_612649 {p : ℕ} (hp : p % 10 = 1) (hd : 612649 ∣ p + 10) :
    NormalForm p :=
  normalForm_of_divisor hp (by decide) (Or.inl hd)

/-- The cross-multiplied identity for a three-term decomposition of `5 / p`. -/
theorem decomposition_of_dvd_612649 {p : ℕ} (hp : p % 10 = 1) (hd : 612649 ∣ p + 10) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
      5 * x * y * z = p * (y * z + x * z + x * y) := by
  obtain ⟨s, k, h, hs, _, hh, hsum, he⟩ := typeII_of_linearDivisor hp hd (by decide)
  have hy : 0 < 2 * p * h := Nat.mul_pos (by omega) hh
  refine ⟨2 * s, 2 * p * h, 2 * p * h * s, by omega, hy, Nat.mul_pos hy hs, ?_⟩
  calc
    _ = (4 * p * p * h * h * s) * (5 * s * 2) := by ring1
    _ = (4 * p * p * h * s) * (p * h + k * h) := by rw [he]; ring1
    _ = _ := by rw [← hsum]; ring1

/-- The residual CRT class with the distinguished linear divisor is solvable. -/
theorem decomposition_of_crt {p : ℕ} (hp : p % 278460 = 1)
    (hcrt : p % 612649 = 612639) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
      5 * x * y * z = p * (y * z + x * z + x * y) :=
  decomposition_of_dvd_612649 (by omega) (by omega)

end SierpinskiWeightTwo
