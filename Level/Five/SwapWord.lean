module

public import Level.FixedTime.Transfer
public import Level.Five.SwapPriceDefs

/-!
# Exchanging one bit with the last one

For unequal endpoints the change in the offset is the same in either
direction. It depends only on the middle word. Moving the exchange past a
leading bit multiplies its size by the slope of that bit.
-/

@[expose] public section

namespace CollatzLocal.Five.Swap

open Finset CollatzPosDens.Level.FixedTime

theorem sum_cons_words {M : Type*} [AddCommMonoid M] (n : ℕ) (f : BWord → M) :
    ∑ w ∈ allWords (n + 1), f w =
      ∑ w ∈ allWords n, (f (true :: w) + f (false :: w)) := by
  have hi : Function.Injective (fun p : Bool × BWord => p.1 :: p.2) := by
    intro p q h
    simp only [List.cons.injEq] at h
    exact Prod.ext h.1 h.2
  rw [allWords, sum_image (fun _ _ _ _ h => hi h), sum_product, Fintype.sum_bool,
    sum_add_distrib]

theorem sum_snoc_words {M : Type*} [AddCommMonoid M] (n : ℕ) (f : BWord → M) :
    ∑ w ∈ allWords (n + 1), f w =
      ∑ w ∈ allWords n, (f (w ++ [true]) + f (w ++ [false])) := by
  induction n generalizing f with
  | zero => rw [sum_cons_words]; simp [allWords]
  | succ n ih =>
    rw [sum_cons_words (n + 1), ih, sum_cons_words n]
    apply sum_congr rfl
    intro w _
    simp only [List.cons_append]
    ac_rfl

theorem sum_ends {M : Type*} [AddCommMonoid M] (n : ℕ) (f : BWord → M) :
    ∑ w ∈ allWords (n + 2), f w =
      ∑ w ∈ allWords n, (f (true :: (w ++ [true])) + f (false :: (w ++ [true])) +
        (f (true :: (w ++ [false])) + f (false :: (w ++ [false])))) := by
  rw [sum_cons_words (n + 1), sum_snoc_words]

noncomputable def slope (b : Bool) : ℝ := if b then 3 / 2 else 1 / 2

theorem slope_pos (b : Bool) : 0 < slope b := by cases b <;> norm_num [slope]

noncomputable def gap (w : BWord) : ℝ := 1 / 2 + (boff w : ℝ) - (bwt w : ℝ) / 4

theorem gap_nil : gap [] = 1 / 4 := by norm_num [gap, boff]

theorem gap_cons (b : Bool) (w : BWord) :
    gap (b :: w) = 1 / 4 + slope b * gap w := by
  rw [gap, boff, bwt_cons, gap]
  cases b <;> norm_num [slope] <;> ring

theorem gap_nonneg (w : BWord) : 0 ≤ gap w := by
  induction w with
  | nil => rw [gap_nil]; norm_num
  | cons b w ih => rw [gap_cons]; exact add_nonneg (by norm_num) (mul_nonneg (slope_pos b).le ih)

theorem cons_change (b : Bool) (v w : BWord) :
    |(boff (b :: v) : ℝ) - boff (b :: w)| = slope b * |(boff v : ℝ) - boff w| := by
  rw [boff, boff]
  cases b <;> norm_num [slope, ← mul_sub, abs_mul, abs_div]

theorem mixed_change (w : BWord) :
    |(boff (true :: (w ++ [false])) : ℝ) - boff (false :: (w ++ [true]))| = gap w := by
  have h : (boff (true :: (w ++ [false])) : ℝ) - boff (false :: (w ++ [true])) =
      gap w := by
    rw [boff, boff, boff_append, boff_append]
    norm_num [gap, boff]
    ring
  rw [h, abs_of_nonneg (gap_nonneg _)]

/-- Distance for the first exchange. An empty tail leaves the only bit in place. -/
noncomputable def edge (b : Bool) (w : BWord) : ℝ :=
  if w.getLastD b = b then 0 else gap w.dropLast

theorem edge_nil (b : Bool) : edge b [] = 0 := by simp [edge]

theorem edge_snoc (b c : Bool) (w : BWord) :
    edge b (w ++ [c]) = if c = b then 0 else gap w := by
  simp [edge]

theorem edge_change (b c : Bool) (w : BWord) :
    edge b (w ++ [c]) =
      |(boff (b :: (w ++ [c])) : ℝ) - boff (c :: (w ++ [b]))| := by
  rw [edge_snoc]
  cases b <;> cases c
  · simp
  · rw [ite_eq_right (by decide), abs_sub_comm, mixed_change]
  · rw [ite_eq_right (by decide), mixed_change]
  · simp

theorem edge_nonneg (b : Bool) (w : BWord) : 0 ≤ edge b w := by
  unfold edge
  split
  · exact le_rfl
  · exact gap_nonneg _

/-- Sum of the absolute changes for all choices of the exchanged position. -/
noncomputable def movement : BWord → ℝ
  | [] => 0
  | b :: w => slope b * movement w + edge b w

theorem movement_nonneg (w : BWord) : 0 ≤ movement w := by
  induction w with
  | nil => simp [movement]
  | cons b w ih =>
    rw [movement]
    exact add_nonneg (mul_nonneg (slope_pos b).le ih) (edge_nonneg _ _)

end CollatzLocal.Five.Swap
end
