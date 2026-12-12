module

public import Level.Five.SwapErrorCount
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The suffix price for a Lipschitz phase

Only the low counts use the signed packet. For these, equality of norms
is enough, so the packet may also contain a common unit phase.
-/

@[expose] public section

namespace CollatzLocal.Five.Swap

open Finset CollatzLocal.Binary CollatzPosDens.Level.FixedTime

theorem Controls.cost_le {m k j : ℕ} {f : BWord → ℂ}
    (h : Controls m (fun _ => 22 / 7 * 3 ^ j / 2 ^ k) f)
    (hm : 0 < m) (hf : ∀ v ∈ allWords m, ‖f v‖ ≤ 1) (d : ℕ) :
    (∑ l ∈ range (m + 1), t ^ l * countPrice m d l f) / 2 ^ m ≤
      A m d + B m * 3 ^ j / 2 ^ k :=
  (h.grouped_le hm hf (by positivity) d).trans (add_le_add le_rfl (movement_price hm j k))

/-- Inequality (5), including the tilt of the prefix. -/
theorem Controls.append_le {m k j d : ℕ} {f : BWord → ℂ} {g : ℕ → ℂ}
    (h : Controls m (fun _ => 22 / 7 * 3 ^ j / 2 ^ k) f)
    (hm : 0 < m) (hf : ∀ v ∈ allWords m, ‖f v‖ ≤ 1)
    (hg : ∀ l ≤ m, 4 ≤ d - l → ‖g l‖ ≤ ‖signedSum m l f‖) :
    (∑ l ∈ range (m + 1), t ^ (j + l) *
      (if 4 ≤ d - l then ‖g l‖ else (m.choose l : ℝ) * R (d - l))) / 2 ^ m ≤
      t ^ j * (A m d + B m * 3 ^ j / 2 ^ k) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.cost_le hm hf d) (pow_nonneg t_pos.le j))
  rw [← mul_div_assoc, mul_sum]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro l hl
  rw [pow_add, ← mul_assoc, countPrice]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (pow_nonneg t_pos.le _) (pow_nonneg t_pos.le _))
  split_ifs with hd
  · exact hg l (Nat.le_of_lt_succ (mem_range.mp hl)) hd
  · exact le_rfl

noncomputable def rotation (a : ℝ) (v : BWord) : ℂ :=
  Complex.exp (Complex.I * ((a * (boff v : ℝ) : ℝ) : ℂ))

noncomputable def signedPhase (a : ℝ) (v : BWord) : ℂ :=
  (-1 : ℂ) ^ num v * rotation a v

theorem norm_rotation (a : ℝ) (v : BWord) : ‖rotation a v‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal _

private theorem rotation_dist (x y : ℝ) :
    ‖Complex.exp (Complex.I * x) - Complex.exp (Complex.I * y)‖ ≤ |x - y| := by
  have he : Complex.exp (Complex.I * x) - Complex.exp (Complex.I * y) =
      Complex.exp (Complex.I * y) *
        (Complex.exp (Complex.I * ((x - y : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add, Complex.ofReal_sub, ← mul_add,
      show (y : ℂ) + (x - (y : ℂ)) = x by ring]
  rw [he, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul, ← Real.norm_eq_abs]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

theorem rotation_controls (m : ℕ) {a K : ℝ} (ha : |a| ≤ K) :
    Controls m (fun _ => K) (rotation a) := by
  intro v _ w _ _
  refine (rotation_dist (a * (boff v : ℝ)) (a * (boff w : ℝ))).trans ?_
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_right ha (abs_nonneg _)

/-- The signed exponential form can be substituted separately at each count. -/
theorem phase_le {m k j d : ℕ} {a : ℝ} {g : ℕ → ℂ}
    (hm : 0 < m) (ha : |a| ≤ 22 / 7 * 3 ^ j / 2 ^ k)
    (hg : ∀ l ≤ m, 4 ≤ d - l → g l = ∑ v ∈ part m l, signedPhase a v) :
    (∑ l ∈ range (m + 1), t ^ (j + l) *
      (if 4 ≤ d - l then ‖g l‖ else (m.choose l : ℝ) * R (d - l))) / 2 ^ m ≤
      t ^ j * (A m d + B m * 3 ^ j / 2 ^ k) := by
  apply (rotation_controls m ha).append_le hm (fun v _ => (norm_rotation a v).le)
  intro l hl hd
  rw [hg l hl hd]
  exact le_rfl

end CollatzLocal.Five.Swap
end
