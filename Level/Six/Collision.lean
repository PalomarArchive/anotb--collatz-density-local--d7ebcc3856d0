module

public import Level.Six.CollisionPairs
public import CollatzPosDens.Mixing.MxLog2Bounds

/-!
# The fair-bit collision estimate for all retained head degrees

Each dyadic threshold contributes at most seven to the first moment
of the truncated offset. This estimate uses unconditional fair bits.
-/

@[expose] public section

open Finset

namespace CollatzPosDens.Band6

theorem cube_card (b : ℕ) : #(cube b) = 2 ^ depth b := by
  simp [cube, Nat.card_Icc]

theorem kept_probability_le (b : ℕ) (S : Finset ℕ) :
    ((2 : ℝ) ^ depth b)⁻¹ * #(kept b S) ≤ 1 := by
  have hsub : kept b S ⊆ cube b := fun _ h => (mem_kept.1 h).1
  have hcnt : #(kept b S) ≤ 2 ^ depth b := (card_le_card hsub).trans_eq (cube_card b)
  rw [inv_mul_le_iff₀ (by positivity), mul_one]
  exact_mod_cast hcnt

private theorem dyadic_majorant (x : ℝ) (J : ℕ) :
    min x (2 ^ J) ≤ 1 + ∑ i ∈ range J, 2 ^ i * (if 2 ^ i ≤ x then (1 : ℝ) else 0) := by
  induction J with
  | zero => simp
  | succ j ih =>
    rw [sum_range_succ]
    by_cases h : 2 ^ j ≤ x
    · rw [ite_eq_left h, mul_one, pow_succ]
      rw [min_eq_right h] at ih
      exact (min_le_right _ _).trans (by linarith)
    · rw [ite_eq_right h, mul_zero, add_zero]
      rw [min_eq_left (not_le.1 h).le] at ih
      exact (min_le_left _ _).trans ih

private theorem threshold_cost (b : ℕ) (S : Finset ℕ) (i : ℕ) :
    2 ^ i * (((2 : ℝ) ^ depth b)⁻¹ * #{β ∈ kept b S | 2 ^ i ≤ height β}) ≤ 7 := by
  have ht := card_setOffset_ge_le (depth b) (y := (2 : ℝ) ^ i) (by positivity)
  have hsub : {β ∈ kept b S | 2 ^ i ≤ height β} ⊆
      {β ∈ (Icc 1 (depth b)).powerset | (2 : ℝ) ^ i ≤ (setOffset β : ℝ)} := by
    intro β hβ
    exact mem_filter.2 ⟨(mem_kept.1 (mem_filter.1 hβ).1).1, (mem_filter.1 hβ).2⟩
  rw [mul_comm, ← le_div_iff₀ (by positivity), ← inv_pow]
  refine le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.2 (card_le_card hsub))
    (by positivity)) ?_
  exact ht.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith))

theorem kept_moment (b : ℕ) (S : Finset ℕ) :
    ((2 : ℝ) ^ depth b)⁻¹ * ∑ β ∈ kept b S, height β ≤ 1 + 7 * (shJ b : ℝ) := by
  set p := ((2 : ℝ) ^ depth b)⁻¹
  calc
    _ ≤ p * ∑ β ∈ kept b S, (1 + ∑ i ∈ range (shJ b),
        2 ^ i * (if 2 ^ i ≤ height β then (1 : ℝ) else 0)) := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun β hβ => ?_) (by positivity)
      have h := dyadic_majorant (height β) (shJ b)
      rwa [min_eq_left (mem_kept.1 hβ).2.2.le] at h
    _ = p * #(kept b S) + ∑ i ∈ range (shJ b),
        2 ^ i * (p * #{β ∈ kept b S | 2 ^ i ≤ height β}) := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, sum_comm, mul_add, mul_sum]
      congr 1
      refine sum_congr rfl fun i _ => ?_
      rw [← mul_sum, sum_boole]
      ring
    _ ≤ 1 + ∑ _i ∈ range (shJ b), (7 : ℝ) :=
      add_le_add (kept_probability_le b S) (sum_le_sum fun i _ => threshold_cost b S i)
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul, mul_comm _ (7 : ℝ)]

theorem log_lower {b : ℕ} (hb : 54000000 ≤ b) : 16 ≤ Real.log b := by
  have hpow : (2 : ℝ) ^ 24 ≤ b := by exact_mod_cast (show 2 ^ 24 ≤ b by omega)
  have hl := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow] at hl
  push_cast at hl
  linarith [log_two_bounds.1]

private theorem shell_bound {b : ℕ} (hb : 54000000 ≤ b) :
    8 + 14 * (shJ b : ℝ) ≤ 42 * Real.log b := by
  have hl := log_lower hb
  have h : 2 * Real.logb 2 b ≤ 2000 / 693 * Real.log b := by
    rw [Real.logb, mul_div_assoc', div_le_iff₀ (by linarith [log_two_bounds.1])]
    nlinarith [log_two_bounds.1]
  linarith [shJ_lt_add_one b]

/-- The squared norms of all degree heads sum to at most 42 log b. -/
theorem collision {b : ℕ} (hb : 54000000 ≤ b) (S : Finset ℕ) :
    ∑ d ∈ S, 3 ^ b * ∑ y, gamma b d y ^ 2 ≤ 42 * Real.log b := by
  refine (gamma_energy (b := b) (by omega) S).trans ?_
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
  linarith only [kept_moment b S, kept_probability_le b S, shell_bound hb]

end CollatzPosDens.Band6
end
