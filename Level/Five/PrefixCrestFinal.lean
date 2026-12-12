module

public import Level.Five.PrefixCrestReduce
public import Level.Five.PrefixCrestTarget
public import Level.Five.LargePrice

/-!
# The marked Fourier estimate

Every primitive character obeys one comparison weight uniformly over
complex marks on the total. At depth 1158 the terminal power law follows
in both the original and the rescaled units.
-/

@[expose] public section
namespace CollatzLocal.Five.Marked
open CollatzPosDens

variable {s : ℕ} {x : ResidueGroup s} {f : ℕ → ℂ}

theorem weighted_bound (hs : 4 ≤ s) (hx : IsUnit x) (hf : Bounded f) :
    Weight.P s * ‖dft s x f‖ ≤ 1 :=
  weighted_of_costs Large.cost320 Large.cost440 hs hx hf

theorem inverse_bound (hs : 4 ≤ s) : Bound s (1 / Weight.P s) := by
  intro x hx f hf
  rw [le_div_iff₀ (Weight.P_pos _), mul_comm]
  exact weighted_bound hs hx hf

/-- The terminal conclusion (19) of the iterated count bound. -/
theorem bound_1158 (hs : 1158 ≤ s) :
    Bound s (0.00000646 * (1158 / (s : ℝ)) ^ (5 / 2 : ℝ)) :=
  fun _ hx _ hf => scale_1158 hs (weighted_bound (by omega) hx hf)

/-- The power bound at the scale used in the entry comparison. -/
theorem power_bound (hs : 1158 ≤ s) :
    Bound s (0.00001 * (1000 / (s : ℝ)) ^ (5 / 2 : ℝ)) :=
  Weight.bound_of_comparison hs fun _ hx _ hf => weighted_bound (by omega) hx hf

theorem power_bound_sq (hs : 1158 ≤ s) (hx : IsUnit x) (hf : Bounded f) :
    ‖dft s x f‖ ^ 2 ≤ (0.00001 : ℝ) ^ 2 * (1000 / (s : ℝ)) ^ (5 : ℕ) :=
  Weight.target_sq hs (norm_nonneg _) (weighted_bound (by omega) hx hf)

/-- The interval form with positive sign in the character. -/
theorem power_interval (hs : 1158 ≤ s) (hx : IsUnit x) (lo hi : ℤ) :
    ‖∑' w : {w : Word | w.length = s},
      ((2 : ℂ) ^ (w : Word).valSum)⁻¹ *
        fxChar s (dyadicRed s ⟨off w, off_mem_dyadicRationals w⟩ * x) *
        (if lo < ((w : Word).valSum : ℤ) ∧ ((w : Word).valSum : ℤ) ≤ hi then 1 else 0)‖ ≤
      0.00001 * (1000 / (s : ℝ)) ^ (5 / 2 : ℝ) :=
  (power_bound hs).positive_interval hx lo hi

end CollatzLocal.Five.Marked
end
