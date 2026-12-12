module

public import Level.Five.Channel

/-!
# Interval noise on a finite abelian group

Each integer from 0 to M−1 contributes equal weight to its multiple
of the step B. Repeated group elements retain their multiplicities.
-/

@[expose] public section

namespace FourRoute
open Finset Real

variable {α : Type*} [AddCommGroup α]

open Classical in
/-- The distribution of a uniform integer in [0,M) times B. -/
noncomputable def interval (B : α) (M : ℕ) (x : α) : ℝ :=
  (M : ℝ)⁻¹ * ∑ i ∈ range M, if i • B = x then (1 : ℝ) else 0

theorem interval_nonneg (B : α) (M : ℕ) (x : α) : 0 ≤ interval B M x := by
  unfold interval
  exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => by split <;> norm_num)

variable [Fintype α]

theorem interval_expectation (B : α) (M : ℕ) (f : α → ℝ) :
    ∑ x, interval B M x * f x = (M : ℝ)⁻¹ * ∑ i ∈ range M, f (i • B) := by
  classical
  calc
    _ = (M : ℝ)⁻¹ * ∑ x, ∑ i ∈ range M, if i • B = x then f x else 0 := by
      rw [mul_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [interval, mul_assoc, sum_mul]
      simp only [ite_mul, one_mul, zero_mul]
    _ = _ := by rw [sum_comm]; simp

theorem sum_interval (B : α) {M : ℕ} (hM : 0 < M) :
    ∑ x, interval B M x = 1 := by
  have h := interval_expectation B M (fun _ => 1)
  simp only [mul_one, sum_const, card_range, nsmul_eq_mul] at h
  exact h.trans (inv_mul_cancel₀ (by positivity))

/-- Averaging the input over translated copies of an interval. -/
theorem convolve_interval (p : α → ℝ) (B : α) (M : ℕ) (y : α) :
    convolve p (interval B M) y = (M : ℝ)⁻¹ * ∑ i ∈ range M, p (y - i • B) :=
  interval_expectation B M (fun z => p (y - z))

theorem convolve_comm (p w : α → ℝ) : convolve p w = convolve w p := by
  funext y
  unfold convolve
  refine Fintype.sum_equiv (Equiv.subLeft y) _ _ fun z => ?_
  change w z * p (y - z) = p (y - z) * w (y - (y - z))
  rw [sub_sub_cancel, mul_comm]

theorem convolve_assoc (p w v : α → ℝ) :
    convolve (convolve p w) v = convolve p (convolve w v) := by
  funext y
  simp only [convolve, mul_sum, sum_mul]
  rw [sum_comm (f := fun u z => v z * w (u - z) * p (y - u))]
  refine sum_congr rfl fun z _ => ?_
  refine Fintype.sum_equiv (Equiv.addRight z) _ _ fun i => ?_
  rw [Equiv.coe_addRight, add_sub_cancel_right, sub_sub, add_comm z i, mul_assoc]

theorem ent_convolve_interval_ge {p : α → ℝ} (hp : ∀ x, 0 ≤ p x)
    (B : α) {M : ℕ} (hM : 0 < M) :
    ent p ≤ ent (convolve p (interval B M)) :=
  ent_convolve_ge hp (interval_nonneg B M) (sum_interval B hM)

end FourRoute
end
