module

public import Level.Five.IntervalBasic

/-!
# Independent digits of a uniform interval

The quotient and remainder digits of an interval of length M*N are
independent uniforms. Their sum may be pushed into any finite abelian
group. Independent noise can only reduce the gain from the next digit.
-/

@[expose] public section

namespace FourRoute
open Finset Real

/-- Partition the indices by the quotient on division by M. -/
theorem sum_range_blocks (f : ℕ → ℝ) (M N : ℕ) :
    (∑ k ∈ range (M * N), f k) =
      ∑ j ∈ range N, ∑ i ∈ range M, f (M * j + i) := by
  induction N with
  | zero => simp
  | succ N ih => rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]

variable {α : Type*} [Fintype α] [AddCommGroup α]

theorem interval_mul (B : α) (M N : ℕ) :
    interval B (M * N) = convolve (interval B M) (interval (M • B) N) := by
  classical
  funext y
  rw [convolve_interval, interval, sum_range_blocks, Nat.cast_mul, mul_inv_rev, mul_assoc]
  refine congrArg ((N : ℝ)⁻¹ * ·) ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [interval]
  refine congrArg ((M : ℝ)⁻¹ * ·) (sum_congr rfl fun i _ => ?_)
  simp only [eq_sub_iff_add_eq, add_nsmul, mul_nsmul, add_comm (i • B) (j • (M • B))]

theorem convolve_interval_mul (p : α → ℝ) (B : α) (M N : ℕ) :
    convolve p (interval B (M * N)) =
      convolve (convolve p (interval B M)) (interval (M • B) N) := by
  rw [interval_mul, convolve_assoc]

theorem convolve_interval_mul_swap (p : α → ℝ) (B : α) (M N : ℕ) :
    convolve p (interval B (M * N)) =
      convolve (convolve p (interval (M • B) N)) (interval B M) := by
  rw [interval_mul, convolve_assoc, convolve_comm (interval B M)]

theorem ent_convolve_interval_mul_ge {p : α → ℝ} (hp : ∀ x, 0 ≤ p x)
    (B : α) (M : ℕ) {N : ℕ} (hN : 0 < N) :
    ent (convolve p (interval B M)) ≤ ent (convolve p (interval B (M * N))) := by
  rw [convolve_interval_mul]
  exact ent_convolve_interval_ge (convolve_nonneg hp (interval_nonneg B M)) _ hN

theorem convolve_shift (p w : α → ℝ) (z : α) :
    convolve (fun x => p (x - z)) w = fun y => convolve p w (y - z) := by
  funext y
  unfold convolve
  refine sum_congr rfl fun i _ => ?_
  rw [sub_right_comm]

/-- Adding an independent summand v reduces the entropy increment due to w. -/
theorem ent_convolve_gain_le {p v w : α → ℝ} (hp : ∀ x, 0 ≤ p x)
    (hv : ∀ z, 0 ≤ v z) (hvs : ∑ z, v z = 1)
    (hw : ∀ z, 0 ≤ w z) (hws : ∑ z, w z = 1) :
    ent (convolve (convolve p v) w) - ent (convolve p v) ≤
      ent (convolve p w) - ent p := by
  have h := convolve_gain_mix (r := fun z y => p (y - z)) hw hws hv (fun _ _ => hp _)
  simp_rw [convolve_shift, ent_shift] at h
  rw [← sum_mul, hvs, one_mul] at h
  exact h

end FourRoute
end
