module

public import Level.Five.IntervalBasic

/-!
# Uniform images of finite initial intervals

An image atom hit by an index has probability at least 1/M, with
equality at every index when the map is injective on the interval.
-/

@[expose] public section

namespace FourRoute
open Finset Real

variable {α : Type*}

open Classical in
noncomputable def rangeLaw (f : ℕ → α) (M : ℕ) (x : α) : ℝ :=
  (M : ℝ)⁻¹ * ∑ i ∈ range M, if f i = x then (1 : ℝ) else 0

theorem rangeLaw_nonneg (f : ℕ → α) (M : ℕ) (x : α) : 0 ≤ rangeLaw f M x := by
  unfold rangeLaw
  exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => by split <;> norm_num)

theorem rangeLaw_lower (f : ℕ → α) {M i : ℕ} (hi : i ∈ range M) :
    (M : ℝ)⁻¹ ≤ rangeLaw f M (f i) := by
  classical
  unfold rangeLaw
  apply le_mul_of_one_le_right (by positivity)
  have h := single_le_sum (s := range M)
    (f := fun j => if f j = f i then (1 : ℝ) else 0)
    (fun _ _ => by split <;> norm_num) hi
  simpa using h

theorem rangeLaw_at {f : ℕ → α} {M : ℕ} (hf : Set.InjOn f ↑(range M))
    {i : ℕ} (hi : i ∈ range M) : rangeLaw f M (f i) = (M : ℝ)⁻¹ := by
  classical
  rw [rangeLaw, sum_eq_single_of_mem i hi]
  · simp
  · intro j hj hji
    exact ite_eq_right (fun h => hji (hf hj hi h))

variable [Fintype α]

theorem rangeLaw_expectation (f : ℕ → α) (M : ℕ) (g : α → ℝ) :
    ∑ x, rangeLaw f M x * g x = (M : ℝ)⁻¹ * ∑ i ∈ range M, g (f i) := by
  classical
  calc
    _ = (M : ℝ)⁻¹ * ∑ x, ∑ i ∈ range M, if f i = x then g x else 0 := by
      rw [mul_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [rangeLaw, mul_assoc, sum_mul]
      simp only [ite_mul, one_mul, zero_mul]
    _ = _ := by rw [sum_comm]; simp

theorem sum_rangeLaw (f : ℕ → α) {M : ℕ} (hM : 0 < M) :
    ∑ x, rangeLaw f M x = 1 := by
  have h := rangeLaw_expectation f M (fun _ => 1)
  simp only [mul_one, sum_const, card_range, nsmul_eq_mul] at h
  exact h.trans (inv_mul_cancel₀ (by positivity))

private theorem ent_rangeLaw_eq (f : ℕ → α) (M : ℕ) :
    ent (rangeLaw f M) = (M : ℝ)⁻¹ * ∑ i ∈ range M, -log (rangeLaw f M (f i)) := by
  have h := rangeLaw_expectation f M (fun x => -log (rangeLaw f M x))
  simpa only [mul_neg, ent, negMulLog_def, neg_mul] using h

theorem ent_rangeLaw_le (f : ℕ → α) {M : ℕ} (hM : 0 < M) :
    ent (rangeLaw f M) ≤ log M := by
  rw [ent_rangeLaw_eq]
  calc
    _ ≤ (M : ℝ)⁻¹ * ∑ _i ∈ range M, log M := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun i hi => ?_) (by positivity)
      have h := log_le_log (by positivity) (rangeLaw_lower f hi)
      rw [log_inv] at h
      linarith
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul, inv_mul_cancel_left₀ (by positivity)]

theorem ent_rangeLaw {f : ℕ → α} {M : ℕ} (hM : 0 < M) (hf : Set.InjOn f ↑(range M)) :
    ent (rangeLaw f M) = log M := by
  rw [ent_rangeLaw_eq, sum_congr rfl (fun i hi => by rw [rangeLaw_at hf hi, log_inv, neg_neg]),
    sum_const, card_range, nsmul_eq_mul, inv_mul_cancel_left₀ (by positivity)]

variable [AddCommGroup α]

theorem ent_interval_le (B : α) {M : ℕ} (hM : 0 < M) :
    ent (interval B M) ≤ log M :=
  ent_rangeLaw_le (fun i => i • B) hM

theorem ent_convolve_interval_le {p : α → ℝ} (hp : ∀ x, 0 ≤ p x)
    (hs : ∑ x, p x = 1) (B : α) {M : ℕ} (hM : 0 < M) :
    ent (convolve p (interval B M)) - ent p ≤ log M := by
  have h := ent_convolve_le_add hp hs (interval_nonneg B M) (sum_interval B hM)
  linarith only [h, ent_interval_le B hM]

end FourRoute
end
