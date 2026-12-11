module

public import Level.Route.Defs

/-!
# Counting residue fibers

Each representative below `P (n + 62)` has a low digit block of length 62
and a quotient below `P n`. Counting on representatives keeps the identity
valid for arbitrary predicates on the integers.
-/

@[expose] public section

namespace Route

open Finset
open scoped Pointwise

noncomputable def fiber (n : ℕ) (p : ℤ → Prop) (y : ℤ) : Finset (ZMod (P n)) := by
  classical
  exact univ.filter fun u => p (y + 3 * (u.val : ℤ))

noncomputable def slice (n : ℕ) (p : ℤ → Prop) (z : ℤ) : Finset (ZMod (P n)) := by
  classical
  exact univ.filter fun u => p (z + Q * (u.val : ℤ))

lemma P_next {n : ℕ} (hn : 1 ≤ n) : P (n + 62) = 3 ^ 62 * P n := by
  unfold P
  rw [show n + 62 - 1 = 62 + (n - 1) by omega, pow_add]

open Classical in
private theorem count_representatives (m : ℕ) [NeZero m] (p : ℤ → Prop) (y d : ℤ) :
    (univ.filter fun u : ZMod m => p (y + d * (u.val : ℤ))).card =
      ∑ i ∈ range m, if p (y + d * (i : ℤ)) then 1 else 0 := by
  rw [card_filter]
  refine sum_bij (fun u _ => u.val) (fun u _ => mem_range.mpr u.val_lt) ?_ ?_ ?_
  · exact fun _ _ _ _ h => ZMod.val_injective m h
  · intro i hi
    exact ⟨(i : ZMod m), mem_univ _, ZMod.val_natCast_of_lt (mem_range.mp hi)⟩
  · exact fun _ _ => rfl

private theorem sum_digit_blocks (a b : ℕ) (f : ℕ → ℕ) :
    ∑ i ∈ range (a * b), f i = ∑ r ∈ range a, ∑ k ∈ range b, f (a * k + r) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.mul_succ, sum_range_add, ih]
    simp only [sum_range_succ, sum_add_distrib]

theorem fiber_count {n : ℕ} (hn : 1 ≤ n) (p : ℤ → Prop) (y : ℤ) :
    (fiber (n + 62) p y).card =
      ∑ r ∈ range (3 ^ 62), (slice n p (y + 3 * (r : ℤ))).card := by
  classical
  unfold fiber slice
  rw [count_representatives, P_next hn, sum_digit_blocks]
  refine sum_congr rfl fun r _ => ?_
  rw [count_representatives]
  refine sum_congr rfl fun k _ => ?_
  have h : y + 3 * ((↑(3 ^ 62 * k + r : ℕ)) : ℤ) =
      y + 3 * (r : ℤ) + Q * (k : ℤ) := by
    unfold Q
    push_cast
    ring
  rw [h]

end Route
