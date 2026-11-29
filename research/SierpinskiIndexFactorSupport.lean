import SierpinskiSemiprimeIndexCover

/-! A remaining index must contain two distinct small prime factors and a
further factor greater than one. The further factor may repeat either prime. -/

namespace SierpinskiIndexFactorSupport

open SierpinskiFiveCofactor (NormalForm)

def pairs : List (ℕ × ℕ) :=
  [(2, 3), (2, 5), (2, 7), (2, 11), (2, 19), (3, 5), (3, 7), (3, 11), (3, 19), (5, 7), (5, 11), (5, 19), (7, 11), (7, 19), (11, 19), (19, 23)]

/-- The sixteen possible unordered pairs of prime factors. -/
def IsListedPair (q r : ℕ) : Prop := (q, r) ∈ pairs ∨ (r, q) ∈ pairs

private instance (q r : ℕ) : Decidable (IsListedPair q r) := by
  unfold IsListedPair
  infer_instance

def Residual (t : ℕ) : Prop :=
  ∃ q r w : ℕ, IsListedPair q r ∧ 1 < w ∧ t = (q * r) * w

/-- Every listed pair consists of two distinct primes. -/
theorem pair_primes {q r : ℕ} (h : IsListedPair q r) :
    q.Prime ∧ r.Prime ∧ q ≠ r := by
  have H : ∀ z ∈ pairs, z.1.Prime ∧ z.2.Prime ∧ z.1 ≠ z.2 := by decide
  rcases h with h | h
  · exact H _ h
  · obtain ⟨hr, hq, hne⟩ := H _ h
    exact ⟨hq, hr, Ne.symm hne⟩

private theorem mem_of_prime_dvd_product {r : ℕ} (hr : r.Prime) (xs : List ℕ)
    (hs : ∀ s ∈ xs, s.Prime) (hd : r ∣ xs.prod) : r ∈ xs := by
  induction xs with
  | nil => simpa using hr.not_dvd_one hd
  | cons a xs ih =>
    rw [List.prod_cons] at hd
    rcases hr.dvd_mul.mp hd with ha | htail
    · have hap := hs a (by simp)
      have he := ((Nat.dvd_prime hap).mp ha).resolve_left hr.ne_one
      simp [he]
    · exact List.mem_cons_of_mem _ (ih (fun s h => hs s (List.mem_cons_of_mem _ h)) htail)

private theorem partner_of_not_coprime {q n : ℕ} (xs : List ℕ)
    (hs : ∀ s ∈ xs, s.Prime) (hpairs : ∀ s ∈ xs, IsListedPair q s)
    (hn : ¬ n.Coprime xs.prod) : ∃ r, r.Prime ∧ IsListedPair q r ∧ r ∣ n := by
  obtain ⟨r,hr,hrn,hrprod⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
  exact ⟨r, hr, hpairs r (mem_of_prime_dvd_product hr xs hs hrprod), hrn⟩

/-- A prime power involves only one distinct prime. -/
theorem prime_power_not_residual {s e : ℕ} (hs : s.Prime) : ¬ Residual (s ^ e) := by
  rintro ⟨q, r, w, hp, _, he⟩
  obtain ⟨hq, hr, hne⟩ := pair_primes hp
  have hqd : q ∣ s^e := ⟨r*w, by rw [he]; ring⟩
  have hrd : r ∣ s^e := ⟨q*w, by rw [he]; ring⟩
  have hqs := ((Nat.dvd_prime hs).mp (hq.dvd_of_dvd_pow hqd)).resolve_left hq.ne_one
  have hrs := ((Nat.dvd_prime hs).mp (hr.dvd_of_dvd_pow hrd)).resolve_left hr.ne_one
  exact hne (hqs.trans hrs.symm)

/-- The index of each remaining prime is divisible by one of the sixteen pairs,
with a nontrivial factor left over. This also applies when the factors repeat. -/
theorem residual_of_no_normalForm {t : ℕ} (hp : (1 + 278460*t).Prime)
    (hf : ¬ NormalForm (1 + 278460*t)) : Residual t := by
  have hbad : ¬ t.Coprime 43890 :=
    fun hc => hf (SierpinskiPrimeIndexCover.normalForm_of_index_coprime hp hc)
  obtain ⟨q,hq,hqt,hqw⟩ := Nat.Prime.not_coprime_iff_dvd.mp hbad
  have hlist := mem_of_prime_dvd_product hq [2, 3, 5, 7, 11, 19] (by decide) hqw
  obtain ⟨n, rfl⟩ := hqt
  have hp' : (1 + (278460*q)*n).Prime := by simpa only [Nat.mul_assoc] using hp
  have hf' : ¬ NormalForm (1 + (278460*q)*n) := by simpa only [Nat.mul_assoc] using hf
  have hpartner : ∃ r, r.Prime ∧ IsListedPair q r ∧ r ∣ n := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hlist
    rcases hlist with rfl | rfl | rfl | rfl | rfl | rfl
    · by_cases hc : n.Coprime 21945
      · exact False.elim (hf' (SierpinskiSemiprimeIndexCover.normalForm_of_index_coprime_q2 hp' hc))
      · exact partner_of_not_coprime [3, 5, 7, 11, 19] (by decide) (by decide) hc
    · by_cases hc : n.Coprime 14630
      · exact False.elim (hf' (SierpinskiSemiprimeIndexCover.normalForm_of_index_coprime_q3 hp' hc))
      · exact partner_of_not_coprime [2, 5, 7, 11, 19] (by decide) (by decide) hc
    · by_cases hc : n.Coprime 8778
      · exact False.elim (hf' (SierpinskiSemiprimeIndexCover.normalForm_of_index_coprime_q5 hp' hc))
      · exact partner_of_not_coprime [2, 3, 7, 11, 19] (by decide) (by decide) hc
    · by_cases hc : n.Coprime 6270
      · exact False.elim (hf' (SierpinskiSemiprimeIndexCover.normalForm_of_index_coprime_q7 hp' hc))
      · exact partner_of_not_coprime [2, 3, 5, 11, 19] (by decide) (by decide) hc
    · by_cases hc : n.Coprime 3990
      · exact False.elim (hf' (SierpinskiSemiprimeIndexCover.normalForm_of_index_coprime_q11 hp' hc))
      · exact partner_of_not_coprime [2, 3, 5, 7, 19] (by decide) (by decide) hc
    · by_cases hc : n.Coprime 53130
      · exact False.elim (hf' (SierpinskiSemiprimeIndexCover.normalForm_of_index_coprime_q19 hp' hc))
      · exact partner_of_not_coprime [2, 3, 5, 7, 11, 23] (by decide) (by decide) hc
  obtain ⟨r, hr, hpair, w, rfl⟩ := hpartner
  have hpos : w ≠ 0 := by
    rintro rfl
    exact Nat.not_prime_one (by simpa only [Nat.mul_zero, Nat.add_zero] using hp)
  have hmany : w ≠ 1 := by
    rintro rfl
    simp only [Nat.mul_one] at hp hf
    exact hf (SierpinskiSemiprimeIndexCover.normalForm_of_semiprime_index hq hr hp)
  exact ⟨q, r, w, hpair, by omega, (Nat.mul_assoc _ _ _).symm⟩

/-- The prime-power index theorem holds for every exponent. -/
theorem normalForm_of_prime_power_index {s e : ℕ} (hs : s.Prime)
    (hp : (1+278460*s^e).Prime) : NormalForm (1+278460*s^e) := by
  by_contra hf
  exact prime_power_not_residual hs (residual_of_no_normalForm hp hf)

#print axioms residual_of_no_normalForm
#print axioms normalForm_of_prime_power_index

end SierpinskiIndexFactorSupport
