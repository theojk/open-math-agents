import SierpinskiSemiprimeRow
import SierpinskiOddThree

/-! The mod-37 restriction for cofactor indices on `t = 12 + 75 * m`. -/

namespace SierpinskiCofactor37

open SierpinskiFiveCofactor (NormalForm)
open SierpinskiSemiprimeIndexCover (Row)

/-- The remaining cofactor residues modulo 37. -/
def residues : List ℕ := [9, 15, 16, 21, 22, 25, 29, 36]

-- From sierpinski_check_even_branch.cover(37) at coordinator revision dab1841.
-- Each row is in the global index t, with period 75 * 37.
private def rows : List Row := [
  ⟨2775, 12, true, [2122, 490620], [11272985, 5213263380, 602726670000],
    [3758369, 1737918000, 200908890000], [3], [105]⟩,
  ⟨2775, 87, false, [1], [982136, 31326750], [327379, 10442250], [3], [5]⟩,
  ⟨2775, 162, true, [128889, 2207790], [9243640606, 316678065210, 2712270015000],
    [1848753899, 63336054600, 542454003000], [5], [14]⟩,
  ⟨2775, 237, true, [5], [11379682, 133243110], [319], [35673, 417690], [74]⟩,
  ⟨2775, 312, false, [25], [173933, 1547000], [86979, 773500], [2], [4]⟩,
  ⟨2775, 387, true, [222], [72716443, 521416350], [749], [97085, 696150], [1]⟩,
  ⟨2775, 462, true, [15], [4028669, 24198174], [869], [4636, 27846], [370]⟩,
  ⟨2775, 612, true, [1], [37], [19], [2], [17502340, 79361100]⟩,
  ⟨2775, 762, false, [4], [10609376, 38636325], [999], [10620, 38675], [1]⟩,
  ⟨2775, 837, false, [3], [15538073, 51515100], [74], [209974, 696150], [1]⟩,
  ⟨2775, 912, true, [15], [6056173, 18427500], [3028094, 9213750], [2], [1693041, 5151510]⟩,
  ⟨2775, 987, false, [6], [1832271, 5151510], [629], [2913, 8190], [5]⟩,
  ⟨2775, 1062, false, [5], [11829043, 30909060], [1554], [7612, 19890], [1]⟩,
  ⟨2775, 1287, false, [2], [35837828, 77272650], [259], [138370, 298350], [1]⟩,
  ⟨2775, 1362, false, [105], [240802, 490620], [629], [383, 780], [3]⟩,
  ⟨2775, 1437, false, [3], [8892170, 17171700], [629], [14137, 27300], [3]⟩,
  ⟨2775, 1512, false, [3], [267322, 490620], [629], [425, 780], [105]⟩,
  ⟨2775, 1737, true, [3330], [33959627, 54253290], [1169], [29053, 46410], [1]⟩,
  ⟨2775, 1812, true, [10], [8021773, 12285000], [1145969, 1755000], [7], [1441629, 2207790]⟩,
  ⟨2775, 1962, false, [1], [7382953, 10442250], [7382954, 10442250], [1], [15]⟩,
  ⟨2775, 2037, false, [3], [7665176, 10442250], [7665179, 10442250], [1], [5]⟩,
  ⟨2775, 2112, false, [1], [117621519, 154545300], [74], [1589480, 2088450], [1]⟩,
  ⟨2775, 2262, true, [222], [186693131, 229033350], [329], [567457, 696150], [1]⟩,
  ⟨2775, 2337, false, [5], [1859319, 2207790], [629], [2956, 3510], [14]⟩,
  ⟨2775, 2412, false, [1], [13432923, 15454530], [629], [21356, 24570], [10]⟩,
  ⟨2775, 2487, false, [1], [46168673, 51515100], [74], [623901, 696150], [3]⟩,
  ⟨2775, 2562, false, [14], [3397215, 3679650], [629], [5401, 5850], [3]⟩,
  ⟨2775, 2637, false, [1], [37], [19], [2], [3969184, 4176900]⟩]

private theorem rows_valid : ∀ row ∈ rows, row.Valid 278460 := by
  decide +kernel

private theorem table : ∀ a ∈ List.range 37,
    a ∈ residues ∨ a = 7 ∨
      ∃ row ∈ rows, row.period = 2775 ∧ row.residue = 12 + 75 * a := by
  decide +kernel

/-- For either parity of `t = 12 + 75 * m`, a prime denominator has a normal form
or `m` is in one of the eight remaining classes modulo 37. -/
theorem normalForm_or_mod37 {m : ℕ} (hp : (1 + 278460 * (12 + 75 * m)).Prime) :
    NormalForm (1 + 278460 * (12 + 75 * m)) ∨ m % 37 ∈ residues := by
  have hm : m % 37 < 37 := Nat.mod_lt m (by decide)
  rcases table (m % 37) (List.mem_range.mpr hm) with hr | hseven | ⟨row, hrow, hperiod, hr⟩
  · exact Or.inr hr
  · exfalso
    have hmod : m ≡ 7 [MOD 37] := by
      change m % 37 = 7 % 37
      exact hseven
    have hd : 37 ∣ 1 + 278460 * (12 + 75 * m) := Nat.dvd_of_mod_eq_zero (calc
      _ = (1 + 278460 * (12 + 75 * 7)) % 37 :=
        (((hmod.mul_left 75).add_left 12).mul_left 278460).add_left 1
      _ = 0 := by decide)
    have hlarge : 37 < 1 + 278460 * (12 + 75 * m) := by omega
    rcases (Nat.dvd_prime hp).mp hd with h | h <;> omega
  · left
    have hsplit : 12 + 75 * m = (12 + 75 * (m % 37)) + 2775 * (m / 37) := by omega
    have hbound : 12 + 75 * (m % 37) < 2775 := by omega
    apply Row.sound_of_mod (rows_valid row hrow)
    rw [hperiod, hr, hsplit, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hbound]

/-- In the branch `p % 23 = 6`, a prime without a normal form satisfies both
cofactor restrictions at the same index `m`. -/
theorem normalForm_or_indexResidues {t : ℕ} (hp : (1 + 278460 * t).Prime)
    (h23 : (1 + 278460 * t) % 23 = 6) :
    NormalForm (1 + 278460 * t) ∨ ∃ m : ℕ, t = 12 + 75 * m ∧
      m % 544939 ∈ SierpinskiOddThree.residues ∧ m % 37 ∈ residues := by
  rcases SierpinskiOddThree.normalForm_or_indexResidues hp h23 with hn | ⟨m, ht, hm⟩
  · exact Or.inl hn
  rw [ht] at hp
  rcases normalForm_or_mod37 hp with hn | hm37
  · left
    rw [ht]
    exact hn
  · exact Or.inr ⟨m, ht, hm, hm37⟩

#print axioms normalForm_or_mod37
#print axioms normalForm_or_indexResidues

end SierpinskiCofactor37
