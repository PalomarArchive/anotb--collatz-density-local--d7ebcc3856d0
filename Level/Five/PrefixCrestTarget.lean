module

public import Level.Five.PrefixWeight

/-!
# Fourier bounds at the terminal comparison scale

The first estimate specializes the weight beyond its last breakpoint.
Negating a primitive frequency changes the sign in the character while
leaving the mark untouched. An interval with signed endpoints is one
bounded test of the exact total.
-/

@[expose] public section
namespace CollatzLocal.Five.Marked
open CollatzPosDens

variable {s : ℕ} {x : ResidueGroup s} {f : ℕ → ℂ}

/-- The scale in (19) of the iterated count estimate. -/
theorem scale_1158 {F : ℝ} (hs : 1158 ≤ s) (h : Weight.P s * F ≤ 1) :
    F ≤ 0.00000646 * (1158 / (s : ℝ)) ^ (5 / 2 : ℝ) := by
  have he : F ≤ 1 / Weight.P s := (le_div_iff₀ (Weight.P_pos _)).mpr (by rwa [mul_comm])
  have htop : 1 / Weight.top ≤ 0.00000646 := by
    rw [← Weight.P_1158]
    exact Weight.inverse_1158.le.trans (by norm_num)
  refine he.trans ?_
  rw [Weight.P, Weight.curve_last (by exact_mod_cast hs),
    one_div, mul_inv, ← Real.inv_rpow (by positivity : (0 : ℝ) ≤ s / 1158),
    inv_div, ← one_div Weight.top]
  exact mul_le_mul_of_nonneg_right htop (by positivity)

/-- Positive character convention, for an arbitrary complex test. -/
theorem Bound.positive {C : ℝ} (h : Bound s C) (hx : IsUnit x) (hf : Bounded f) :
    ‖∑' w : {w : Word | w.length = s},
      ((2 : ℂ) ^ (w : Word).valSum)⁻¹ *
        fxChar s (dyadicRed s ⟨off w, off_mem_dyadicRationals w⟩ * x) *
        f (w : Word).valSum‖ ≤ C := by
  simpa only [dft, core, term, mul_neg, neg_neg] using h (-x) hx.neg f hf

/-- The interval test of the entry comparison uses a strict lower endpoint. -/
theorem Bound.positive_interval {C : ℝ} (h : Bound s C) (hx : IsUnit x) (lo hi : ℤ) :
    ‖∑' w : {w : Word | w.length = s},
      ((2 : ℂ) ^ (w : Word).valSum)⁻¹ *
        fxChar s (dyadicRed s ⟨off w, off_mem_dyadicRationals w⟩ * x) *
        (if lo < ((w : Word).valSum : ℤ) ∧ ((w : Word).valSum : ℤ) ≤ hi then 1 else 0)‖ ≤ C := by
  refine h.positive (f := fun n => if lo < (n : ℤ) ∧ (n : ℤ) ≤ hi then 1 else 0) hx ?_
  intro n
  by_cases hn : lo < (n : ℤ) ∧ (n : ℤ) ≤ hi <;> simp [hn]

end CollatzLocal.Five.Marked
end
