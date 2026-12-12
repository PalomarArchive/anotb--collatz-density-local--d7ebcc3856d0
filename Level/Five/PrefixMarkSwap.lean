module

public import Level.Five.PrefixMarkSlope
public import Level.Five.SwapError
public import Level.Five.SwapPrice

/-!
# The short-skip discount for marked characters

The live part of each second-block count uses the single-swap estimate
when at least four letters remain. Other counts receive the full binomial
charge with their own remaining depth, including depth zero.
-/

@[expose] public section
namespace CollatzLocal.Five.Marked
open Finset CollatzPosDens Swap

private theorem append_le {s k m : ℕ} (hm : 0 < m) {x : ResidueGroup s} {a : ℤ}
    (hx : x = 2 ^ (k + m - 1) * (a : ResidueGroup s)) (ha : Odd a)
    (hb : 2 ^ (k + m) * |a| ≤ (3 : ℤ) ^ s) {P : ℝ} (hP : 0 ≤ P) {f : ℕ → ℂ}
    (hp : ∀ n i, P * price s n i x f ≤ t ^ i * R (s - i)) (i : ℕ) :
    (∑ j ∈ range (m + 1), P * packetPrice s k m i j x f) / 2 ^ m ≤
      t ^ i * (A m (s - i) + B m * 3 ^ i / 2 ^ k) := by
  refine le_trans ?_ (packet_le hm hx ha hb i (s - i))
  refine div_le_div_of_nonneg_right (sum_le_sum fun j _ => ?_) (by positivity)
  have h := hp (k + m) (i + j)
  rw [Nat.sub_sub]
  by_cases hd : 4 ≤ s - (i + j)
  · rw [ite_eq_left hd, packetPrice_eq (by omega : i + j < s), mul_left_comm,
      mul_comm (t ^ (i + j))]
    rw [R, ite_eq_left hd, mul_one] at h
    exact mul_le_mul_of_nonneg_left h (norm_nonneg _)
  · rw [ite_eq_right hd]
    refine (mul_le_mul_of_nonneg_left (packetPrice_le s k m i j x f) hP).trans ?_
    rw [mul_left_comm, mul_left_comm (t ^ (i + j))]
    exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)

/-- The marked character is bounded by the cost in (6) at the actual depth. -/
theorem swap_cost {s k m : ℕ} (hm : 0 < m) {x : ResidueGroup s} {a : ℤ}
    (hx : x = 2 ^ (k + m - 1) * (a : ResidueGroup s)) (ha : Odd a)
    (hb : 2 ^ (k + m) * |a| ≤ (3 : ℤ) ^ s) {f : ℕ → ℂ} (hf : Bounded f) {P : ℝ} (hP : 0 ≤ P)
    (hp : ∀ n i, P * price s n i x f ≤ t ^ i * R (s - i)) :
    P * ‖dft s x f‖ ≤ cost m k s := by
  refine (two_cuts_le (k := k) (m := m) x hf hP (fun i _ => hp k i)
    (fun i _ => append_le hm hx ha hb hP hp i)).trans_eq ?_
  rw [cost]
  refine sum_congr rfl fun i _ => ?_
  rw [p, mul_assoc, mul_min_of_nonneg _ _ (by unfold t; positivity : 0 ≤ t ^ i)]

/-- Uniform discount over all centered skips from one through 164. Here `n = u + 1`. -/
theorem Slope.short_upper {s n : ℕ} {P : ℝ} (h : Slope s P) (hs : 15 ≤ s)
    (h2 : Bound 2 0.66) (h3 : Bound 3 0.45) (hlo : 2 ≤ n) (hhi : n ≤ 165)
    {x : ResidueGroup s} (hu : IsUnit x) {a : ℤ}
    (hx : x = 2 ^ (n - 1) * (a : ResidueGroup s)) (ha : Odd a)
    (hb : 2 ^ n * |a| ≤ (3 : ℤ) ^ s) {f : ℕ → ℂ} (hf : Bounded f) :
    P * ‖dft s x f‖ ≤ (upper n : ℝ) / 1000000000 := by
  have hm : 0 < suffix n := lt_of_lt_of_le (by decide : 0 < 2) (suffix_bounds hlo).1
  have he := Nat.sub_add_cancel (suffix_bounds hlo).2
  refine le_trans ?_ (cost_upper hlo hhi (s0_centered hs ha hb))
  exact swap_cost (k := n - suffix n) hm (by rwa [he]) ha (by rwa [he]) hf h.nonneg
    (h.price_le (by omega) h2 h3 hu hf)

theorem Slope.short_skip {s n : ℕ} {P : ℝ} (h : Slope s P) (hs : 15 ≤ s)
    (h2 : Bound 2 0.66) (h3 : Bound 3 0.45) (hlo : 2 ≤ n) (hhi : n ≤ 165)
    {x : ResidueGroup s} (hu : IsUnit x) {a : ℤ}
    (hx : x = 2 ^ (n - 1) * (a : ResidueGroup s)) (ha : Odd a)
    (hb : 2 ^ n * |a| ≤ (3 : ℤ) ^ s) {f : ℕ → ℂ} (hf : Bounded f) :
    P * ‖dft s x f‖ < 1 := by
  refine (h.short_upper hs h2 h3 hlo hhi hu hx ha hb hf).trans_lt ?_
  unfold upper
  split_ifs <;> norm_num

end CollatzLocal.Five.Marked
end
