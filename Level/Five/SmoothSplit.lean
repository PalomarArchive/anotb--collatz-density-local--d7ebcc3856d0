module

public import Level.Five.IntervalBasic
public import Level.Five.SmoothPush
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Refining a group coordinate by an independent finite digit

For a slot map s and observed W, draw i uniformly and write W = s(i) + b.
The two-coordinate entropy increases by log N. Merging the coordinates of
any joint law can lose at most that amount. The residual coordinate b is
measured directly in the group, so no modular division is needed.
-/

@[expose] public section
namespace FourRoute.Smooth
open Finset Real

variable {α : Type*} [Fintype α] [AddCommGroup α] {N : ℕ}

def assemble (s : Fin N → α) (z : Fin N × α) : α := s z.1 + z.2

noncomputable def refinement (s : Fin N → α) (p : α → ℝ) (z : Fin N × α) : ℝ :=
  (N : ℝ)⁻¹ * p (assemble s z)

theorem sum_assemble (s : Fin N → α) (f : α → ℝ) :
    ∑ z, f (assemble s z) = N * ∑ x, f x := by
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ _i : Fin N, ∑ x, f x := by
      refine sum_congr rfl fun i _ => ?_
      exact Equiv.sum_comp (Equiv.addLeft (s i)) f
    _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

omit [Fintype α] in
theorem refinement_nonneg {p : α → ℝ} (hp : ∀ x, 0 ≤ p x) (s : Fin N → α)
    (z : Fin N × α) : 0 ≤ refinement s p z :=
  mul_nonneg (by positivity) (hp _)

theorem push_refinement (hN : 0 < N) (s : Fin N → α) (p : α → ℝ) :
    push (refinement s p) (assemble s) = p := by
  classical
  funext x
  calc
    _ = N * ∑ y, if y = x then (N : ℝ)⁻¹ * p y else 0 :=
      sum_assemble s (fun y => if y = x then (N : ℝ)⁻¹ * p y else 0)
    _ = p x := by simp [← mul_assoc, mul_inv_cancel₀ (by positivity : (N : ℝ) ≠ 0)]

theorem sum_refinement (hN : 0 < N) (s : Fin N → α) {p : α → ℝ}
    (hs : ∑ x, p x = 1) : ∑ z, refinement s p z = 1 := by
  rw [← sum_push _ (assemble s), push_refinement hN, hs]

theorem ent_refinement (hN : 0 < N) (s : Fin N → α) {p : α → ℝ}
    (hs : ∑ x, p x = 1) : ent (refinement s p) = ent p + log N := by
  have hn : (0 : ℝ) < N := by positivity
  have he : ent (fun z => p (assemble s z)) = N * ent p :=
    sum_assemble s (fun x => negMulLog (p x))
  unfold refinement
  rw [ent_scale, he, sum_assemble, hs, mul_one]
  simp only [negMulLog_def, log_inv, neg_mul_neg]
  rw [inv_mul_cancel_left₀ hn.ne', ← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul, add_comm]

/-- The uniform refinement of the merged law is a comparison law for Gibbs'
inequality. This accounts for at most N choices of the original digit. -/
theorem ent_assemble (hN : 0 < N) (s : Fin N → α) {p : Fin N × α → ℝ}
    (hp : ∀ z, 0 ≤ p z) (hs : ∑ z, p z = 1) :
    ent p ≤ ent (push p (assemble s)) + log N := by
  let q := push p (assemble s)
  have hn : (0 : ℝ) < N := by positivity
  have hq : ∑ x, q x = 1 := (sum_push _ _).trans hs
  have hpos (z) (hz : 0 < p z) : 0 < q (assemble s z) := hz.trans_le (le_push hp _ _)
  have he : ent q = ∑ z, -p z * log (q (assemble s z)) := by
    have h := push_test p (assemble s) (fun x => -log (q x))
    simpa only [ent, q, negMulLog_def, mul_neg, neg_mul] using h
  calc
    _ ≤ ∑ z, -p z * log (refinement s q z) :=
      ent_le_cross hp hs (refinement_nonneg (push_nonneg hp _) s) (sum_refinement hN s hq).le
        (fun z hz => mul_pos (inv_pos.mpr hn) (hpos z hz))
    _ = ∑ z, (-p z * log (q (assemble s z)) + p z * log N) := by
      refine sum_congr rfl fun z _ => ?_
      rcases (hp z).eq_or_lt with h | h
      · simp [← h]
      rw [refinement, log_mul (inv_pos.mpr hn).ne' (hpos z h).ne', log_inv]
      ring
    _ = _ := by rw [sum_add_distrib, ← he, ← sum_mul, hs, one_mul]

/-- Reflecting the uniform digit changes the residual marginal by a fixed
translation. Its entropy equals that of positive interval noise. -/
theorem ent_residual (a : α) (N : ℕ) (p : α → ℝ) :
    ent (fun y => ∑ i : Fin N, refinement (fun j => j.val • a) p (i, y)) =
      ent (convolve p (interval a N)) := by
  let r := -((N - 1) • a)
  have he : (fun y => ∑ i : Fin N, refinement (fun j => j.val • a) p (i, y)) =
      fun y => convolve p (interval a N) (y - r) := by
    funext y
    rw [convolve_interval]
    simp only [refinement, assemble, ← mul_sum]
    rw [Fin.sum_univ_eq_sum_range (fun i => p (i • a + y)) N,
      ← sum_range_reflect (fun i => p (y - r - i • a)) N]
    refine congrArg ((N : ℝ)⁻¹ * ·) (sum_congr rfl fun i hi => ?_)
    have hi' : i < N := mem_range.mp hi
    have ht : (N - 1) • a = i • a + (N - 1 - i) • a := by
      rw [← add_nsmul, Nat.add_sub_of_le (by omega : i ≤ N - 1)]
    rw [show y - r = y + (N - 1) • a by unfold r; rw [sub_neg_eq_add], ht]
    congr 1
    abel
  rw [he, ent_shift]

end FourRoute.Smooth
end
