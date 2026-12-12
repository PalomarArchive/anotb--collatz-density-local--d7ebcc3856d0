module

public import Level.Five.KrawPhaseWord
public import Mathlib.Analysis.Real.Sqrt

/-!
# Tilted binary moments

Keep the weighted sums unnormalized until the fair factor is needed.
The first moment of the offset has a finite geometric formula. The
square-root moment includes the angle constant from the phase estimate.
-/

@[expose] public section
namespace CollatzLocal.Five.Kraw
open Finset CollatzPosDens.Level.FixedTime

noncomputable def Z (z : ℝ) : ℝ := (1 + z) / 2
noncomputable def p (z : ℝ) : ℝ := z / (1 + z)

/-- The coefficient of the fixed-prefix error in (11). -/
noncomputable def B (M : ℕ) (z : ℝ) : ℝ :=
  11 / 7 * p z * Z z ^ M * ∑ i ∈ range M, (1 / 2 + p z) ^ i

private theorem ones_false (w : BWord) : ones (false :: w) = ones w := by simp [ones]
private theorem ones_true (w : BWord) : ones (true :: w) = ones w + 1 := by simp [ones]

theorem weight_sum (n : ℕ) (z : ℝ) :
    ∑ w ∈ allWords n, z ^ ones w = (1 + z) ^ n := by
  induction n with
  | zero => simp [allWords]
  | succ n ih =>
    rw [sum_words_cons, ← sum_add_distrib, pow_succ, ← ih, sum_mul]
    refine sum_congr rfl fun w _ => ?_
    rw [ones_false, ones_true, pow_succ]
    ring

private theorem boff_false (w : BWord) :
    (boff (false :: w) : ℝ) = 1 / 2 * (boff w : ℝ) := by norm_num [boff]

private theorem boff_true (w : BWord) :
    (boff (true :: w) : ℝ) = 1 / 2 + 3 / 2 * (boff w : ℝ) := by norm_num [boff]

/-- The first moment under the exponential tilt, before division by 2^n. -/
theorem boff_sum (n : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    ∑ w ∈ allWords n, z ^ ones w * (boff w : ℝ) =
      (1 + z) ^ n * (p z / 2) * ∑ i ∈ range n, (1 / 2 + p z) ^ i := by
  have hp : (1 + z) * p z = z := mul_div_cancel₀ _ (by positivity)
  have hq : (1 + z) * (1 / 2 + p z) = (1 + 3 * z) / 2 := by rw [mul_add, hp]; ring
  induction n with
  | zero => simp [allWords, boff]
  | succ n ih =>
    calc
      _ = z / 2 * (∑ w ∈ allWords n, z ^ ones w) +
          (1 + 3 * z) / 2 * (∑ w ∈ allWords n, z ^ ones w * (boff w : ℝ)) := by
        rw [sum_words_cons, ← sum_add_distrib, mul_sum, mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun w _ => ?_
        rw [ones_false, ones_true, boff_false, boff_true, pow_succ]
        ring
      _ = _ := by
        rw [weight_sum, ih, ← hq, pow_succ, sum_range_succ',
          show z / 2 = (1 + z) * (p z / 2) by rw [← mul_div_assoc, hp]]
        simp_rw [pow_succ (1 / 2 + p z), ← sum_mul]
        ring

theorem B_eq (M : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    22 / 7 * ((2 : ℝ) ^ M)⁻¹ * (∑ v ∈ allWords M, z ^ ones v * (boff v : ℝ)) = B M z := by
  rw [boff_sum M hz, B, Z, div_pow]
  ring

noncomputable def slopeRoot (w : BWord) : ℝ := Real.sqrt (bwt w : ℝ)
noncomputable def offsetRoot (w : BWord) : ℝ := Real.sqrt (44 / 7 * (boff w : ℝ))

private noncomputable def stepRoot (z : ℝ) : ℝ := Real.sqrt (1 / 2) + z * Real.sqrt (3 / 2)

private theorem stepRoot_nonneg {z : ℝ} (hz : 0 ≤ z) : 0 ≤ stepRoot z := by
  unfold stepRoot
  positivity

private theorem stepRoot_le {z : ℝ} (hz : 0 ≤ z) (ht : z ≤ 41 / 40) :
    stepRoot z ≤ 0.9692 * (1 + z) := by
  have h₀ : Real.sqrt (1 / 2) ≤ 0.70711 := by rw [Real.sqrt_le_iff]; norm_num
  have h₁ : Real.sqrt (3 / 2) ≤ 1.22475 := by rw [Real.sqrt_le_iff]; norm_num
  exact (add_le_add h₀ (mul_le_mul_of_nonneg_left h₁ hz)).trans (by linarith only [ht])

private theorem slopeRoot_sum (n : ℕ) (z : ℝ) :
    ∑ w ∈ allWords n, z ^ ones w * slopeRoot w = stepRoot z ^ n := by
  induction n with
  | zero => simp [allWords, slopeRoot]
  | succ n ih =>
    rw [sum_words_cons, ← sum_add_distrib, pow_succ, ← ih, sum_mul]
    refine sum_congr rfl fun w _ => ?_
    have h₀ : (bwt (false :: w) : ℝ) = 1 / 2 * (bwt w : ℝ) := by norm_num [bwt_cons]
    have h₁ : (bwt (true :: w) : ℝ) = 3 / 2 * (bwt w : ℝ) := by norm_num [bwt_cons]
    unfold slopeRoot stepRoot
    rw [ones_false, ones_true, pow_succ, h₀, h₁, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    ring

/-- Uniform decay of the square-root slope under every admissible tilt. -/
theorem slopeRoot_sum_le (n : ℕ) {z : ℝ} (hz : 0 ≤ z) (ht : z ≤ 41 / 40) :
    ∑ w ∈ allWords n, z ^ ones w * slopeRoot w ≤ (0.9692 * (1 + z)) ^ n := by
  rw [slopeRoot_sum]
  exact pow_le_pow_left₀ (stepRoot_nonneg hz) (stepRoot_le hz ht) n

private theorem offsetRoot_false (w : BWord) :
    offsetRoot (false :: w) = Real.sqrt (1 / 2) * offsetRoot w := by
  unfold offsetRoot
  rw [boff_false, mul_left_comm, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]

private theorem offsetRoot_true (w : BWord) :
    offsetRoot (true :: w) ≤ 9 / 5 + Real.sqrt (3 / 2) * offsetRoot w := by
  have hw : 0 ≤ (boff w : ℝ) := Rat.cast_nonneg.mpr (boff_nonneg w)
  unfold offsetRoot
  rw [boff_true, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3 / 2), Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  rw [add_sq, Real.sq_sqrt (by positivity)]
  linarith only [Real.sqrt_nonneg (3 / 2 * (44 / 7 * (boff w : ℝ)))]

/-- The factor 30 includes both the uniform geometric sum and the rotation constant. -/
theorem offsetRoot_sum_le (n : ℕ) {z : ℝ} (hz : 0 ≤ z) (ht : z ≤ 41 / 40) :
    ∑ w ∈ allWords n, z ^ ones w * offsetRoot w ≤ 30 * (1 + z) ^ n := by
  induction n with
  | zero => norm_num [allWords, offsetRoot, boff]
  | succ n ih =>
    calc
      _ ≤ 9 / 5 * z * (∑ w ∈ allWords n, z ^ ones w) +
          stepRoot z * (∑ w ∈ allWords n, z ^ ones w * offsetRoot w) := by
        rw [sum_words_cons, ← sum_add_distrib, mul_sum, mul_sum, ← sum_add_distrib]
        refine sum_le_sum fun w _ => ?_
        rw [ones_false, ones_true, offsetRoot_false]
        refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left (offsetRoot_true w)
          (pow_nonneg hz (ones w + 1)))).trans_eq ?_
        rw [pow_succ, stepRoot]
        ring
      _ ≤ 9 / 5 * z * (1 + z) ^ n + 0.9692 * (1 + z) * (30 * (1 + z) ^ n) := by
        rw [weight_sum]
        exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left ih (stepRoot_nonneg hz)).trans
          (mul_le_mul_of_nonneg_right (stepRoot_le hz ht) (by positivity)))
      _ = (9 / 5 * z + 30 * 0.9692 * (1 + z)) * (1 + z) ^ n := by ring
      _ ≤ 30 * (1 + z) * (1 + z) ^ n :=
        mul_le_mul_of_nonneg_right (by linarith only [ht]) (by positivity)
      _ = _ := by rw [pow_succ]; ring

end CollatzLocal.Five.Kraw
end
