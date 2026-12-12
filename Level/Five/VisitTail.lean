module

public import Level.Five.VisitTailFair
public import Level.Five.ClockLate

/-!
# Endpoints of the terminal visit interval

Observe the count one bit before each candidate length. At the lower
endpoint the count falls short of its mean by at least the full width
sqrt(S log S). At the upper endpoint it exceeds its mean by strictly
more than half that width. Both observation times are at most 0.245 S.
-/

@[expose] public section

namespace CollatzLocal.Five.LateTarget

open Finset CollatzPosDens.Level.FixedTime

variable {S : ℕ} {ℓ : ℝ}

private theorem prefix_bounds (h : LateTarget S ℓ) {D : ℕ} (hd : D ≤ lateH S ℓ) :
    1 ≤ lateB ℓ D - 1 ∧ lateB ℓ D - 1 ≤ S ∧
    ((lateB ℓ D - 1 : ℕ) : ℝ) ≤ 0.245 * S ∧
    ((lateB ℓ D - 1 : ℕ) : ℝ) = (lateB ℓ D : ℝ) - 1 := by
  have h3 : 0 ≤ L3 := Real.logb_nonneg (by norm_num) (by norm_num)
  have hb : (2 : ℝ) ≤ lateB ℓ D := by
    linarith only [h.start, h.lo, (h.visit D).1, mul_nonneg h3 (Nat.cast_nonneg D)]
  have hb' : 2 ≤ lateB ℓ D := by exact_mod_cast hb
  have he : ((lateB ℓ D - 1 : ℕ) : ℝ) = (lateB ℓ D : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hu : ((lateB ℓ D - 1 : ℕ) : ℝ) ≤ 0.245 * S := by
    linarith only [h.length_le hd, he]
  have hS : ((lateB ℓ D - 1 : ℕ) : ℝ) ≤ S := by linarith only [hu, h.start]
  exact ⟨by omega, Nat.cast_le.mp hS, hu, he⟩

private theorem prefix_exp {N : ℕ} {a t : ℝ} (hs : 2 ^ 31 ≤ (S : ℝ)) (hn : 1 ≤ N)
    (hu : (N : ℝ) ≤ 0.245 * S) (ht : 0 ≤ t) (ha : t * 0.245 ≤ 2 * a ^ 2) :
    Real.exp (-2 * (a * lateWidth S) ^ 2 / N) ≤ (S : ℝ) ^ (-t) := by
  have hS : 1 ≤ (S : ℝ) := le_trans (by norm_num) hs
  have hlog := Real.log_nonneg hS
  have h0 : 0 < (S : ℝ) := zero_lt_one.trans_le hS
  have hN : 0 < (N : ℝ) := Nat.cast_pos.mpr hn
  have hw : lateWidth S ^ 2 = S * Real.log S :=
    Real.sq_sqrt (mul_nonneg h0.le hlog)
  rw [Real.rpow_def_of_pos h0, Real.exp_le_exp, div_le_iff₀ hN, mul_pow, hw]
  linarith only [mul_le_mul_of_nonneg_left hu (mul_nonneg ht hlog),
    mul_le_mul_of_nonneg_right ha (mul_nonneg h0.le hlog)]

/-- The mean count at the initial observation time exceeds the low index
by at least the full visit width. -/
theorem tail_left_sharp (h : LateTarget S ℓ) :
    bmass ((allWords S).filter (fun w => ones (w.take (lateB ℓ (lateK S) - 1)) < lateK S)) ≤
      (S : ℝ) ^ (-7 : ℝ) := by
  obtain ⟨hn, hns, hu, he⟩ := h.prefix_bounds h.indices.1.le
  refine (take_ones_lt_le hn hns (x := 1 * lateWidth S)
    (mul_nonneg zero_le_one (lateWidth_nonneg S)) ?_).trans
      (prefix_exp h.start hn hu (t := 7) (by norm_num) (by norm_num))
  have hg := h.gap
  unfold clockGamma at hg
  linarith only [he, h.start, hg, (h.visit (lateK S)).1, lateWidth_le h.start]

/-- The strict inequality from observing one bit before the ceiling
allows a weak upper count test. -/
theorem tail_right_sharp (h : LateTarget S ℓ) :
    bmass ((allWords S).filter (fun w =>
      lateH S ℓ ≤ ones (w.take (lateB ℓ (lateH S ℓ) - 1)))) ≤ (S : ℝ) ^ (-2 : ℝ) := by
  obtain ⟨hn, hns, hu, he⟩ := h.prefix_bounds (le_refl (lateH S ℓ))
  refine (take_ones_ge_le hn hns (x := 0.5 * lateWidth S)
    (mul_nonneg (by norm_num) (lateWidth_nonneg S)) ?_).trans
      (prefix_exp h.start hn hu (t := 2) (by norm_num) (by norm_num))
  have hg := h.horizon.1
  unfold clockGamma at hg
  linarith only [he, hg, (h.visit (lateH S ℓ)).2]

/-- A common allowance for both endpoints in the terminal comparison. -/
theorem tail_sum (h : LateTarget S ℓ) :
    bmass ((allWords S).filter (fun w => ones (w.take (lateB ℓ (lateK S) - 1)) < lateK S)) +
    bmass ((allWords S).filter (fun w =>
      lateH S ℓ ≤ ones (w.take (lateB ℓ (lateH S ℓ) - 1)))) ≤
      3 * (S : ℝ) ^ (-1.9 : ℝ) := by
  have hS : 1 ≤ (S : ℝ) := le_trans (by norm_num) h.start
  have hl := h.tail_left_sharp.trans
    (Real.rpow_le_rpow_of_exponent_le hS (show (-7 : ℝ) ≤ -1.9 by norm_num))
  have hr := h.tail_right_sharp.trans
    (Real.rpow_le_rpow_of_exponent_le hS (show (-2 : ℝ) ≤ -1.9 by norm_num))
  linarith only [hl, hr, Real.rpow_nonneg (Nat.cast_nonneg S) (-1.9 : ℝ)]

theorem tail_left (h : LateTarget S ℓ) :
    bmass ((allWords S).filter (fun w => ones (w.take (lateB ℓ (lateK S) - 1)) < lateK S)) ≤
      3 * (S : ℝ) ^ (-1.9 : ℝ) := by
  refine le_trans (le_add_of_nonneg_right ?_) h.tail_sum
  exact sum_nonneg fun _ _ => by positivity

theorem tail_right (h : LateTarget S ℓ) :
    bmass ((allWords S).filter (fun w =>
      lateH S ℓ ≤ ones (w.take (lateB ℓ (lateH S ℓ) - 1)))) ≤
      3 * (S : ℝ) ^ (-1.9 : ℝ) := by
  refine le_trans (le_add_of_nonneg_left ?_) h.tail_sum
  exact sum_nonneg fun _ _ => by positivity

end CollatzLocal.Five.LateTarget
end
