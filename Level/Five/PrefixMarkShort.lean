module

public import Level.Five.PrefixMarkSwap
import Level.Dyadic.Short

/-!
# A common discount for the first 165 centered skips

For an odd numerator the mixed packet of length two has norm at most
1.848 by the existing quarter-phase estimate. For positive skips the
single-swap comparison uses a separate suffix length in each row.
-/

@[expose] public section
namespace CollatzLocal.Five.Marked
open Finset CollatzPosDens CollatzLocal.Binary Swap

theorem Slope.weighted_packet {s k : ℕ} {P : ℝ} (h : Slope s P) (hk : k + 4 ≤ s)
    {x : ResidueGroup s} (hx : IsUnit x) {f : ℕ → ℂ} (hf : Bounded f) :
    (2 : ℝ) ^ k * (P * ‖dft s x f‖) ≤
      ∑ i ∈ range (k + 1), ‖packet s k i x‖ * t ^ i := by
  have he := congrArg norm (grouped_before (by omega : k < s) x hf)
  rw [norm_mul, norm_pow, Complex.norm_ofNat] at he
  rw [mul_left_comm, he]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) h.nonneg).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  have hi' := mem_range_succ_iff.mp hi
  have hi₀ : i ≤ s := by omega
  rw [norm_mul, mul_left_comm, continuation_eq hi₀]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have hc := h.cap (s - i) (by omega) (Nat.sub_le s i)
    _ ((unit_shift hx k).map (residueReduction (Nat.sub_le s i))) _ (hf.shift k)
  rwa [Nat.sub_sub_self hi₀] at hc

/-- No initial skip. Both mixed orders have the same continuation, even with a mark. -/
theorem Slope.odd_centered {s : ℕ} {P : ℝ} (h : Slope s P) (hs : 6 ≤ s)
    {a : ℤ} (ha : Odd a) (hb : 2 * |a| ≤ (3 : ℤ) ^ s) (hu : IsUnit (a : ResidueGroup s))
    {f : ℕ → ℂ} (hf : Bounded f) :
    P * ‖dft s (a : ResidueGroup s) f‖ ≤ 0.987 := by
  have h0 : ‖packet s 2 0 (a : ResidueGroup s)‖ = 1 := by
    rw [packet, show part 2 0 = {[false, false]} by decide, sum_singleton, AddChar.norm_apply]
  have h2 : ‖packet s 2 2 (a : ResidueGroup s)‖ = 1 := by
    rw [packet, show part 2 2 = {[true, true]} by decide, sum_singleton, AddChar.norm_apply]
  have hq := short_phase s (-a) ha.neg (by rwa [abs_neg])
  rw [Int.cast_neg, neg_mul] at hq
  have ht := short_total s (a : ResidueGroup s)
  rw [totalWeight, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_zero, h0, h2] at ht
  have hw := h.weighted_packet (k := 2) hs hu hf
  rw [sum_range_succ, sum_range_succ, sum_range_succ, sum_range_zero, h0, h2, t] at hw
  linarith only [hw, ht, hq]

/-- Uniform gap from one at every short skip, including the odd case. -/
theorem Slope.centered_discount {s u : ℕ} {P : ℝ} (h : Slope s P) (hs : 15 ≤ s)
    (h2 : Bound 2 0.66) (h3 : Bound 3 0.45) (hu : u ≤ 164)
    {x : ResidueGroup s} (hx : IsUnit x) {a : ℤ}
    (he : x = 2 ^ u * (a : ResidueGroup s)) (ha : Odd a)
    (hb : 2 ^ (u + 1) * |a| ≤ (3 : ℤ) ^ s) {f : ℕ → ℂ} (hf : Bounded f) :
    P * ‖dft s x f‖ ≤ 0.987 := by
  rcases Nat.eq_zero_or_pos u with rfl | hu'
  · rw [pow_zero, one_mul] at he
    subst x
    exact h.odd_centered (by omega) ha (by simpa using hb) hx hf
  · refine (h.short_upper hs h2 h3 (by omega : 2 ≤ u + 1) (by omega) hx he ha hb hf).trans ?_
    unfold upper
    split_ifs <;> norm_num

end CollatzLocal.Five.Marked
end
