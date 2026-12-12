module

public import Level.Five.SwapWord
public import Level.Dyadic.Bin

/-!
# A paired estimate for each suffix count

The deviation multiplies the last sign minus the mean of all signs by
the word length. Removing the first bit leaves the shorter deviation plus
the last sign minus the first. The latter difference pairs the two mixed
orders with the same middle word, so only differences of phases appear.
-/

@[expose] public section

namespace CollatzLocal.Five.Swap

open Finset CollatzLocal.Binary CollatzPosDens.Level.FixedTime

/-- The phase may have a separate Lipschitz constant on each count class. -/
def Controls (n : ℕ) (c : ℕ → ℝ) (f : BWord → ℂ) : Prop :=
  ∀ v ∈ allWords n, ∀ w ∈ allWords n, ones v = ones w →
    ‖f v - f w‖ ≤ c (ones v) * |(boff v : ℝ) - boff w|

private theorem count_cons (b : Bool) (v : BWord) :
    ones (b :: v) = ones v + if b then 1 else 0 := by cases b <;> simp [ones]

theorem Controls.cons {n : ℕ} {c : ℕ → ℝ} {f : BWord → ℂ}
    (h : Controls (n + 1) c f) (b : Bool) :
    Controls n (fun l => c (l + if b then 1 else 0) * slope b) (fun v => f (b :: v)) := by
  intro v hv w hw he
  have hv' : b :: v ∈ allWords (n + 1) := by simpa [mem_allWords] using mem_allWords.mp hv
  have hw' : b :: w ∈ allWords (n + 1) := by simpa [mem_allWords] using mem_allWords.mp hw
  have hh := h _ hv' _ hw' (by rw [count_cons, count_cons, he])
  rw [count_cons, cons_change, ← mul_assoc] at hh
  exact hh

noncomputable def deviation (w : BWord) : ℂ :=
  w.length * (-1 : ℂ) ^ num w - (w.length - 2 * (ones w : ℂ))

theorem sign_last (w : BWord) (b : Bool) :
    (-1 : ℂ) ^ num (w ++ [b]) = if b then -1 else 1 := by
  induction w with
  | nil => cases b <;> norm_num [num]
  | cons a w ih =>
    cases a with
    | false => exact ih
    | true =>
      have he : (-1 : ℂ) ^ (2 ^ (w ++ [b]).length) = 1 := by
        rw [List.length_append, List.length_singleton, pow_succ', pow_mul]
        norm_num
      rw [List.cons_append, num, pow_add, he, one_mul, pow_mul,
        show (-1 : ℂ) ^ 3 = -1 by norm_num, ih]

theorem deviation_edge (b r : Bool) (w : BWord) :
    deviation (b :: (w ++ [r])) - deviation (w ++ [r]) =
      (if r then -1 else 1 : ℂ) - (if b then -1 else 1 : ℂ) := by
  have h : (-1 : ℂ) ^ num (b :: (w ++ [r])) = if r then -1 else 1 :=
    sign_last (b :: w) r
  rw [deviation, deviation, h, sign_last, count_cons, List.length_cons]
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_add, Nat.cast_one,
    Nat.cast_zero] <;> ring

private noncomputable def firstTerm (f : BWord → ℂ) (v : BWord) : ℂ :=
  (deviation (true :: v) - deviation v) * f (true :: v) +
  (deviation (false :: v) - deviation v) * f (false :: v)

private noncomputable def firstCost (c : ℕ → ℝ) (v : BWord) : ℝ :=
  c (ones (true :: v)) * edge true v + c (ones (false :: v)) * edge false v

private theorem Controls.first {n : ℕ} {c : ℕ → ℝ} {f : BWord → ℂ}
    (h : Controls (n + 1) c f) :
    ‖∑ v ∈ allWords n, firstTerm f v‖ ≤ ∑ v ∈ allWords n, firstCost c v := by
  cases n with
  | zero => norm_num [allWords, firstTerm, firstCost, deviation, num, ones, edge_nil]
  | succ n =>
    rw [sum_snoc_words, sum_snoc_words]
    refine (norm_sum_le _ _).trans (sum_le_sum ?_)
    intro w hw
    have hlen := mem_allWords.mp hw
    have ht : true :: (w ++ [false]) ∈ allWords (n + 1 + 1) := by
      simp [mem_allWords, hlen]
    have hf : false :: (w ++ [true]) ∈ allWords (n + 1 + 1) := by
      simp [mem_allWords, hlen]
    have he : ones (true :: (w ++ [false])) = ones (false :: (w ++ [true])) := by
      simp [ones]
    have hp := h _ ht _ hf he
    rw [mixed_change] at hp
    have hd : firstTerm f (w ++ [true]) + firstTerm f (w ++ [false]) =
        2 * (f (true :: (w ++ [false])) - f (false :: (w ++ [true]))) := by
      simp only [firstTerm, deviation_edge, Bool.false_eq_true, ↓reduceIte]
      ring
    rw [hd, norm_mul, Complex.norm_ofNat]
    refine (mul_le_mul_of_nonneg_left hp (by norm_num : (0 : ℝ) ≤ 2)).trans_eq ?_
    simp only [firstCost, edge_snoc, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, he]
    ring

/-- Removing successive leading bits accounts for each possible swap once. -/
theorem Controls.deviation_bound {n : ℕ} {c : ℕ → ℝ} {f : BWord → ℂ}
    (h : Controls n c f) :
    ‖∑ v ∈ allWords n, deviation v * f v‖ ≤
      ∑ v ∈ allWords n, c (ones v) * movement v := by
  induction n generalizing c f with
  | zero => simp [allWords, deviation, movement]
  | succ n ih =>
    have hd : ∑ v ∈ allWords (n + 1), deviation v * f v =
        (∑ v ∈ allWords n, deviation v * f (true :: v)) +
        (∑ v ∈ allWords n, deviation v * f (false :: v)) +
        ∑ v ∈ allWords n, firstTerm f v := by
      rw [sum_cons_words, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun v _ => ?_
      unfold firstTerm
      ring
    rw [hd, sum_cons_words]
    refine (norm_add_le _ _).trans ((add_le_add
      ((norm_add_le _ _).trans (add_le_add (ih (h.cons true)) (ih (h.cons false))))
      h.first).trans_eq ?_)
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun v _ => ?_
    simp only [firstCost, count_cons, movement]
    ring

/-- Isolating one count does not alter the constant on that count. -/
theorem Controls.part_bound {n : ℕ} {K : ℝ} {f : BWord → ℂ}
    (h : Controls n (fun _ => K) f) (l : ℕ) :
    ‖∑ v ∈ part n l, deviation v * f v‖ ≤ K * ∑ v ∈ part n l, movement v := by
  have hm : Controls n (fun i => if i = l then K else 0)
      (fun v => if ones v = l then f v else 0) := by
    intro v hv w hw he
    simp only [← he]
    split_ifs
    · exact h v hv w hw he
    · simp
  have ht := hm.deviation_bound
  simp only [part, sum_filter, mul_sum, mul_ite, ite_mul, mul_zero, zero_mul] at ht ⊢
  exact ht

end CollatzLocal.Five.Swap
end
