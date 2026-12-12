module

public import Level.Five.FiltersDefs
public import CollatzPosDens.Transfer.TransferAbsMean
import CollatzPosDens.Mixing.MxAvgContraction

/-!
# Uniform averages and nested projections

Reversing the two finite sums proves self-adjointness. A finer
projection fixes every coarser projection, and self-adjointness
gives the same composition law in the opposite order.
-/

@[expose] public section
namespace CollatzLocal.Five

open CollatzPosDens Finset

variable {D i j k m n : ℕ}

theorem sum_abs_proj_le (k : ℕ) (f : ResidueGroup D → ℝ) :
    ∑ y, |proj k f y| ≤ ∑ y, |f y| :=
  sum_abs_fiberAvg_le (min_le_right k D) f

theorem sum_abs_detail_le (m n : ℕ) (f : ResidueGroup D → ℝ) :
    ∑ y, |detail m n f y| ≤ 2 * ∑ y, |f y| := by
  refine (sum_le_sum fun y _ => abs_sub (proj n f y) (proj m f y)).trans ?_
  rw [sum_add_distrib, two_mul]
  exact add_le_add (sum_abs_proj_le n f) (sum_abs_proj_le m f)

theorem residueAvg_abs_proj_le (k : ℕ) (f : ResidueGroup D → ℝ) :
    residueAvg D (fun y => |proj k f y|) ≤ residueAvg D (fun y => |f y|) := by
  rw [residueAvg_def, residueAvg_def]
  exact mul_le_mul_of_nonneg_left (sum_abs_proj_le k f) (by positivity)

theorem residueAvg_abs_detail_le (m n : ℕ) (f : ResidueGroup D → ℝ) :
    residueAvg D (fun y => |detail m n f y|) ≤ 2 * residueAvg D (fun y => |f y|) := by
  rw [residueAvg_def, residueAvg_def, mul_left_comm (2 : ℝ)]
  exact mul_le_mul_of_nonneg_left (sum_abs_detail_le m n f) (by positivity)

/-- The kernel is symmetric in its two endpoints. -/
theorem proj_self_adjoint (k : ℕ) (f g : ResidueGroup D → ℝ) :
    residueAvg D (fun y => proj k f y * g y) = residueAvg D (fun y => f y * proj k g y) := by
  rw [residueAvg_def, residueAvg_def]
  congr 1
  simp only [proj, fiberAvg, sum_filter, mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  by_cases h : residueReduction (min_le_right k D) x = residueReduction (min_le_right k D) y
  · simp only [h, ↓reduceIte]
    ring
  · simp [h, Ne.symm h]

private theorem eq_of_avg_mul {f g : ResidueGroup D → ℝ}
    (h : ∀ v : ResidueGroup D → ℝ,
      residueAvg D (fun y => f y * v y) = residueAvg D (fun y => g y * v y)) : f = g := by
  funext x
  have he := h (fun y => if y = x then 1 else 0)
  rw [residueAvg_def, residueAvg_def] at he
  have hs := mul_left_cancel₀ (by positivity : ((3 : ℝ) ^ D)⁻¹ ≠ 0) he
  simpa [mul_ite] using hs

theorem proj_finer (hij : i ≤ j) (f : ResidueGroup D → ℝ) :
    proj j (proj i f) = proj i f := by
  rcases le_total j D with hj | hj
  · refine proj_of_invariant hj _ fun x y he =>
      proj_eq_of_residueReduction_eq (hij.trans hj) f ?_
    simpa only [residueReduction_residueReduction] using congrArg (residueReduction hij) he
  · exact proj_eq_of_le hj _

theorem proj_coarser (hij : i ≤ j) (f : ResidueGroup D → ℝ) :
    proj i (proj j f) = proj i f := by
  apply eq_of_avg_mul
  intro g
  rw [proj_self_adjoint, proj_self_adjoint j, proj_finer hij, proj_self_adjoint i]

/-- No depth constraints are needed because both arguments are capped at D. -/
theorem proj_proj (i j : ℕ) (f : ResidueGroup D → ℝ) :
    proj i (proj j f) = proj (min i j) f := by
  rcases le_total i j with h | h
  · rw [min_eq_left h, proj_coarser h]
  · rw [min_eq_right h, proj_finer h]

@[simp] theorem proj_idem (i : ℕ) (f : ResidueGroup D → ℝ) :
    proj i (proj i f) = proj i f := proj_finer le_rfl f

theorem proj_of_fixed_of_le (hij : i ≤ j) {f : ResidueGroup D → ℝ}
    (hf : proj i f = f) : proj j f = f := by
  simpa only [hf] using proj_finer hij f

theorem proj_zero_of_le (hij : i ≤ j) {g : ResidueGroup D → ℝ}
    (hg : proj j g = 0) : proj i g = 0 := by
  rw [← proj_coarser hij, hg]
  exact proj_const i 0

/-- A function determined by the first k digits factors out of the average. -/
theorem proj_mul_of_fixed (f : ResidueGroup D → ℝ) {g : ResidueGroup D → ℝ}
    (hg : proj k g = g) :
    proj k (fun y => f y * g y) = fun y => proj k f y * g y := by
  funext y
  have hxy (x : ResidueGroup D)
      (h : residueReduction (min_le_right k D) x = residueReduction (min_le_right k D) y) :
      g x = g y := by
    have he : proj k g x = proj k g y := fiberAvg_eq_of_residueReduction_eq _ g h
    rwa [hg] at he
  unfold proj fiberAvg
  rw [mul_assoc, sum_mul]
  exact congrArg _ (sum_congr rfl fun x hx => congrArg (f x * ·) (hxy x (mem_filter.mp hx).2))

/-- Uniform lifting commutes with every projection, including levels
above the original depth. -/
theorem proj_lift (h : n ≤ D) (k : ℕ) (f : ResidueGroup n → ℝ) :
    proj k (fun x => f (residueReduction h x)) = fun x => proj k f (residueReduction h x) := by
  rcases le_total k n with hk | hk
  · rw [proj_eq_fiberAvg (hk.trans h), proj_eq_fiberAvg hk]
    funext y
    have hs := sum_comp_residueReduction h (fun x =>
      if residueReduction hk x = residueReduction hk (residueReduction h y) then f x else 0)
    simp only [residueReduction_residueReduction] at hs
    simp only [fiberAvg, sum_filter, residueReduction_residueReduction, hs]
    rw [three_zpow_sub_eq_inv (hk.trans h), three_zpow_sub_eq_inv hk,
      show (3 : ℝ) ^ (D - k) = 3 ^ (D - n) * 3 ^ (n - k) by
        rw [← pow_add, show D - n + (n - k) = D - k by omega]]
    field_simp
  · rw [proj_eq_of_le hk, proj_of_fixed_of_le hk (proj_of_lift h f)]

theorem detail_lift (h : n ≤ D) (i j : ℕ) (f : ResidueGroup n → ℝ) :
    detail i j (fun x => f (residueReduction h x)) =
      fun x => detail i j f (residueReduction h x) := by
  funext y
  rw [detail, detail, proj_lift, proj_lift]

end CollatzLocal.Five
end
