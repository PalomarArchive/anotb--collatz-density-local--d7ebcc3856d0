module

public import CollatzPosDens.Mixing.MxFiberAvg

/-!
# Projections at a fixed ternary depth

The projection at k keeps the first k ternary digits. Levels at or
above the ambient depth D give the identity. The difference of two
projections therefore has the same domain at every pair of levels.
-/

@[expose] public section
namespace CollatzLocal.Five

open CollatzPosDens Finset

/-- Conditional average given the first k digits, capped at depth D. -/
noncomputable def proj {D : ℕ} (k : ℕ) (f : ResidueGroup D → ℝ) : ResidueGroup D → ℝ :=
  fiberAvg (min_le_right k D) f

/-- Difference of two conditional averages on the same ambient group. -/
noncomputable def detail {D : ℕ} (m n : ℕ) (f : ResidueGroup D → ℝ)
    (y : ResidueGroup D) : ℝ := proj n f y - proj m f y

variable {D k : ℕ}

private theorem proj_at {j : ℕ} (he : min k D = j) (hj : j ≤ D)
    (f : ResidueGroup D → ℝ) : proj k f = fiberAvg hj f := by
  subst j
  rfl

theorem proj_eq_fiberAvg (hk : k ≤ D) (f : ResidueGroup D → ℝ) :
    proj k f = fiberAvg hk f := proj_at (min_eq_left hk) hk f

theorem proj_eq_of_le (hk : D ≤ k) (f : ResidueGroup D → ℝ) : proj k f = f := by
  rw [proj_at (min_eq_right hk) le_rfl]
  exact funext (fiberAvg_self f)

@[simp] theorem proj_self (f : ResidueGroup D → ℝ) : proj D f = f := proj_eq_of_le le_rfl f

theorem proj_eq_of_residueReduction_eq (hk : k ≤ D) (f : ResidueGroup D → ℝ)
    {x y : ResidueGroup D} (hxy : residueReduction hk x = residueReduction hk y) :
    proj k f x = proj k f y := by
  rw [proj_eq_fiberAvg hk]
  exact fiberAvg_eq_of_residueReduction_eq hk f hxy

/-- A function constant on the level-k fibers is fixed by projection. -/
theorem proj_of_invariant (hk : k ≤ D) (f : ResidueGroup D → ℝ)
    (hf : ∀ x y, residueReduction hk x = residueReduction hk y → f x = f y) :
    proj k f = f := by
  rw [proj_eq_fiberAvg hk]
  funext y
  calc
    fiberAvg hk f y = fiberAvg hk (fun _ => f y) y := by
      unfold fiberAvg
      congr 1
      exact sum_congr rfl fun x hx => hf x y (mem_filter.mp hx).2
    _ = f y := fiberAvg_const hk _ _

theorem proj_of_lift (hk : k ≤ D) (g : ResidueGroup k → ℝ) :
    proj k (fun x => g (residueReduction hk x)) = fun x => g (residueReduction hk x) :=
  proj_of_invariant hk _ fun _ _ h => congrArg g h

theorem proj_add (k : ℕ) (f g : ResidueGroup D → ℝ) :
    proj k (fun y => f y + g y) = fun y => proj k f y + proj k g y := by
  funext y
  simp only [proj, fiberAvg, sum_add_distrib, mul_add]

theorem proj_sub (k : ℕ) (f g : ResidueGroup D → ℝ) :
    proj k (fun y => f y - g y) = fun y => proj k f y - proj k g y := by
  funext y
  simp only [proj, fiberAvg, sum_sub_distrib, mul_sub]

theorem proj_add_apply (k : ℕ) (f g : ResidueGroup D → ℝ) (y : ResidueGroup D) :
    proj k (fun x => f x + g x) y = proj k f y + proj k g y := congrFun (proj_add k f g) y

theorem proj_sub_apply (k : ℕ) (f g : ResidueGroup D → ℝ) (y : ResidueGroup D) :
    proj k (fun x => f x - g x) y = proj k f y - proj k g y := congrFun (proj_sub k f g) y

@[simp] theorem proj_const (k : ℕ) (a : ℝ) :
    proj k (fun _ : ResidueGroup D => a) = fun _ => a := funext (fiberAvg_const _ a)

theorem proj_const_apply (k : ℕ) (a : ℝ) (y : ResidueGroup D) :
    proj k (fun _ => a) y = a := fiberAvg_const _ a y

theorem proj_const_mul (k : ℕ) (a : ℝ) (f : ResidueGroup D → ℝ) :
    proj k (fun y => a * f y) = fun y => a * proj k f y := by
  funext y
  simp only [proj, fiberAvg, ← mul_sum]
  ring

theorem proj_sum {ι : Type*} (k : ℕ) (s : Finset ι) (f : ι → ResidueGroup D → ℝ) :
    proj k (fun y => ∑ i ∈ s, f i y) = fun y => ∑ i ∈ s, proj k (f i) y := by
  funext y
  simp only [proj, fiberAvg, ← mul_sum]
  rw [sum_comm]

theorem proj_mono (k : ℕ) {f g : ResidueGroup D → ℝ} (h : ∀ y, f y ≤ g y) :
    ∀ y, proj k f y ≤ proj k g y := by
  intro y
  unfold proj fiberAvg
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => h x) (by positivity)

theorem proj_nonneg (k : ℕ) {f : ResidueGroup D → ℝ} (hf : ∀ y, 0 ≤ f y) :
    ∀ y, 0 ≤ proj k f y := by
  intro y
  simpa only [proj_const] using proj_mono k (f := fun _ => 0) hf y

@[simp] theorem residueAvg_proj (k : ℕ) (f : ResidueGroup D → ℝ) :
    residueAvg D (proj k f) = residueAvg D f := residueAvg_fiberAvg _ f

@[simp] theorem residueAvg_detail (m n : ℕ) (f : ResidueGroup D → ℝ) :
    residueAvg D (detail m n f) = 0 := by
  unfold detail
  rw [residueAvg_sub, residueAvg_proj, residueAvg_proj, sub_self]

end CollatzLocal.Five
end
