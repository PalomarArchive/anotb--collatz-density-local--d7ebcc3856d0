module

public import Level.Five.Channel
import Mathlib.Data.Fintype.BigOperators

/-!
# Relabeling finite laws and joint transitions

A common finite sample space can encode a randomized move together
with its input. The two labels of each outcome induce a transport on
the target alphabet, without choosing conditional probabilities.
-/

@[expose] public section
namespace FourRoute.Smooth
open Finset Real

variable {Ω α : Type*} [Fintype Ω] [Fintype α]

open Classical in
noncomputable def push (p : Ω → ℝ) (u : Ω → α) (y : α) : ℝ :=
  ∑ i, if u i = y then p i else 0

omit [Fintype α] in
theorem push_nonneg {p : Ω → ℝ} (hp : ∀ i, 0 ≤ p i) (u : Ω → α) (y : α) :
    0 ≤ push p u y := by
  refine sum_nonneg fun i _ => ?_
  split
  · exact hp i
  · exact le_rfl

omit [Fintype α] in
theorem le_push {p : Ω → ℝ} (hp : ∀ i, 0 ≤ p i) (u : Ω → α) (i : Ω) :
    p i ≤ push p u (u i) := by
  classical
  unfold push
  refine le_trans ?_ (single_le_sum (f := fun j => if u j = u i then p j else 0)
    (fun j _ => by split <;> first | exact hp j | exact le_rfl) (mem_univ i))
  simp

theorem push_test (p : Ω → ℝ) (u : Ω → α) (f : α → ℝ) :
    ∑ y, push p u y * f y = ∑ i, p i * f (u i) := by
  classical
  simp only [push, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  simp

theorem sum_push (p : Ω → ℝ) (u : Ω → α) : ∑ y, push p u y = ∑ i, p i := by
  simpa only [mul_one] using push_test p u (fun _ => 1)

/-- The joint mass of two functions of the same random outcome. -/
theorem push_transport {p : Ω → ℝ} (hp : ∀ i, 0 ≤ p i) {R : α → α → Prop}
    (u v : Ω → α) (h : ∀ i, 0 < p i → R (u i) (v i)) :
    ∃ A, Transport R (push p u) (push p v) A := by
  classical
  let A := fun x y => ∑ i, if u i = x then (if v i = y then p i else 0) else 0
  refine ⟨A, ?_⟩
  constructor
  · intro x y
    refine sum_nonneg fun i _ => ?_
    split_ifs <;> first | exact hp i | exact le_rfl
  · intro x
    unfold A push
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    by_cases hx : u i = x <;> simp [hx]
  · intro y
    unfold A push
    rw [sum_comm]
    simp
  · intro x y hxy
    refine sum_eq_zero fun i _ => ?_
    split_ifs with hx hy
    · exact le_antisymm (le_of_not_gt fun hi => hxy (hx ▸ hy ▸ h i hi)) (hp i)
    · rfl
    · rfl

variable {R : Ω → Ω → Prop} {p q : Ω → ℝ} {T : Ω → Ω → ℝ}

omit [Fintype α] in
theorem push_first (ht : Transport R p q T) (u : Ω → α) :
    push (fun z : Ω × Ω => T z.1 z.2) (fun z => u z.1) = push p u := by
  classical
  funext x
  unfold push
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  by_cases hx : u i = x <;> simp [hx, ht.row]

omit [Fintype α] in
theorem push_second (ht : Transport R p q T) (u : Ω → α) :
    push (fun z : Ω × Ω => T z.1 z.2) (fun z => u z.2) = push q u := by
  classical
  funext x
  unfold push
  rw [Fintype.sum_prod_type_right]
  refine sum_congr rfl fun i _ => ?_
  by_cases hx : u i = x <;> simp [hx, ht.col]

theorem convolve_push [AddCommGroup α] (p : Ω → ℝ) (u : Ω → α) (w : α → ℝ) (y : α) :
    convolve (push p u) w y = ∑ i, p i * w (y - u i) := by
  rw [← channelOutput_noise]
  exact push_test p u (fun z => w (y - z))

end FourRoute.Smooth
end
