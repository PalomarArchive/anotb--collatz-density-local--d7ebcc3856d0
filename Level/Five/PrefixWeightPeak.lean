module

public import Level.Five.PrefixWeightRatio
public import Level.Five.PrefixWeightTail
public import Level.Five.PrefixMarkPeak
import Mathlib.Tactic.Ring

/-!
# Prices at a maximum of the marked comparison

At a retained count each translated mark is bounded by the comparison
at the remaining depth. Exhausted counts are covered by the original
unit bound for the mark.
-/

@[expose] public section

namespace CollatzLocal.Five.Weight

open CollatzPosDens Marked Swap

theorem comparison : Comparison P where
  nonneg s _ := (P_pos s).le
  first := P_four.le
  growth _ _ _ hd := P_growth hd

variable {s : ℕ} {x : ResidueGroup s} {f : ℕ → ℂ}

theorem peak_unit (hp : Peak P s x f) (k i : ℕ) :
    P s / (P s * ‖dft s x f‖) * price s k i x f ≤ P s := by
  have hv : 0 < P s * ‖dft s x f‖ := zero_lt_one.trans hp.above
  exact (mul_le_of_le_one_right (div_nonneg (P_pos s).le hv.le)
    (hp.bounded.price_le_one s k i x)).trans (div_le_self (P_pos s).le hp.above.le)

theorem peak_price {i : ℕ} (hp : Peak P s x f) (k : ℕ) (hd : 4 ≤ s - i) :
    P s / (P s * ‖dft s x f‖) * price s k i x f ≤ P s / P (s - i) := by
  have hi : i < s := by omega
  have he := hp.lower (s - i) hd (Nat.sub_le s i)
    _ ((unit_shift hp.unit k).map (residueReduction (Nat.sub_le s i))) _ (hp.bounded.shift k)
  rw [price, ite_eq_left hi, continuation_eq hi.le, div_mul_eq_mul_div,
    div_le_div_iff₀ (zero_lt_one.trans hp.above) (P_pos _)]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left he (P_pos s).le)
  ring

/-- The threshold is the first integer depth allowed by the centered numerator. -/
theorem peak_medium {u i : ℕ} (hp : Peak P s x f) (hy : 200 * (u + 1) < 317 * s)
    (k : ℕ) (hd : 4 ≤ s - i) (hi : 200 * (u + 1) / 317 + 1 - 205 ≤ i) :
    P s / (P s * ‖dft s x f‖) * price s k i x f ≤
      (b / t) ^ (200 * (u + 1) / 317 + 1 - 205) * t ^ i :=
  (peak_price hp k hd).trans (medium_nat (y := 200 * (u + 1) / 317 + 1) (by omega) hi hd)

theorem peak_low {u i : ℕ} (hp : Peak P s x f) (hy : 200 * (u + 1) < 317 * s)
    (k : ℕ) (hd : 4 ≤ s - i) (hi : i < 200 * (u + 1) / 317 + 1 - 205) :
    P s / (P s * ‖dft s x f‖) * price s k i x f ≤
      b ^ (200 * (u + 1) / 317 + 1 - 205) :=
  (peak_price hp k hd).trans (low_nat (y := 200 * (u + 1) / 317 + 1) (by omega) hi)

theorem peak_long {i : ℕ} {y : ℝ} (hp : Peak P s x f) (h₀ : 205 ≤ y)
    (hy : y ≤ (s : ℝ)) (k : ℕ) (hd : 4 ≤ s - i) :
    P s / (P s * ‖dft s x f‖) * price s k i x f ≤ envelope y i :=
  (peak_price hp k hd).trans (long h₀ hy hd)

theorem peak_raw (hp : Peak P s x f) (k i : ℕ) :
    P s / (P s * ‖dft s x f‖) * price s k i x f ≤ P (4 + i) := by
  by_cases hd : 4 ≤ s - i
  · exact (peak_price hp k hd).trans (raw_ratio hd)
  · exact (peak_unit hp k i).trans (P_mono (by omega))

theorem peak_retained {i : ℕ} {y w : ℝ} (hp : Peak P s x f) (hy : y ≤ (s : ℝ))
    (k : ℕ) (hi : (i : ℝ) ≤ w) (hd : 4 ≤ s - i) :
    P s / (P s * ‖dft s x f‖) * price s k i x f ≤ curve y / curve (y - w) :=
  (peak_price hp k hd).trans (retained hy hi hd)

theorem peak_omitted {i : ℕ} {w : ℝ} (hp : Peak P s x f) (k : ℕ) (hi : w ≤ (i : ℝ)) :
    P s / (P s * ‖dft s x f‖) * price s k i x f ≤
      curve (4 + w) * (5 / 6 : ℝ) ^ w * (6 / 5 : ℝ) ^ i :=
  (peak_raw hp k i).trans (omitted_tilt hi)

end CollatzLocal.Five.Weight
end
