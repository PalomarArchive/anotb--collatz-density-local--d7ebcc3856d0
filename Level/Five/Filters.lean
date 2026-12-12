module

public import Level.Five.FiltersLaw
public import Level.Five.FiltersDft

/-!
# Orthogonal ternary details

For m ≤ n the detail at (m,n] is fixed by projection at n and
annihilated by projection at m. Thus adjacent or disjoint details are
orthogonal under the uniform residue average. Squared means telescope.
-/

@[expose] public section
namespace CollatzLocal.Five

open CollatzPosDens Finset

variable {D k m n p q : ℕ}

theorem detail_add (m n : ℕ) (f g : ResidueGroup D → ℝ) :
    detail m n (fun y => f y + g y) = fun y => detail m n f y + detail m n g y := by
  funext y
  simp only [detail, proj_add]
  ring

theorem detail_sub (m n : ℕ) (f g : ResidueGroup D → ℝ) :
    detail m n (fun y => f y - g y) = fun y => detail m n f y - detail m n g y := by
  funext y
  simp only [detail, proj_sub]
  ring

theorem detail_const_mul (m n : ℕ) (a : ℝ) (f : ResidueGroup D → ℝ) :
    detail m n (fun y => a * f y) = fun y => a * detail m n f y := by
  funext y
  simp only [detail, proj_const_mul, mul_sub]

theorem detail_sum {ι : Type*} (m n : ℕ) (s : Finset ι) (f : ι → ResidueGroup D → ℝ) :
    detail m n (fun y => ∑ i ∈ s, f i y) = fun y => ∑ i ∈ s, detail m n (f i) y := by
  funext y
  simp only [detail, proj_sum, sum_sub_distrib]

@[simp] theorem detail_self (m : ℕ) (f : ResidueGroup D → ℝ) : detail m m f = 0 := by
  funext y
  simp [detail]

theorem detail_telescope (m n p : ℕ) (f : ResidueGroup D → ℝ) :
    (fun y => detail m n f y + detail n p f y) = detail m p f := by
  funext y
  unfold detail
  ring

theorem detail_self_adjoint (m n : ℕ) (f g : ResidueGroup D → ℝ) :
    residueAvg D (fun y => detail m n f y * g y) =
      residueAvg D (fun y => f y * detail m n g y) := by
  simp only [detail, sub_mul, mul_sub, residueAvg_sub, proj_self_adjoint]

theorem proj_detail (k m n : ℕ) (f : ResidueGroup D → ℝ) :
    proj k (detail m n f) = detail (min k m) (min k n) f := by
  unfold detail
  rw [proj_sub, proj_proj, proj_proj]

theorem detail_proj (m n k : ℕ) (f : ResidueGroup D → ℝ) :
    detail m n (proj k f) = detail (min m k) (min n k) f := by
  unfold detail
  rw [proj_proj, proj_proj]

theorem proj_detail_zero (hkm : k ≤ m) (hmn : m ≤ n) (f : ResidueGroup D → ℝ) :
    proj k (detail m n f) = 0 := by
  rw [proj_detail, min_eq_left hkm, min_eq_left (hkm.trans hmn), detail_self]

theorem proj_detail_eq (hmn : m ≤ n) (hnk : n ≤ k) (f : ResidueGroup D → ℝ) :
    proj k (detail m n f) = detail m n f := by
  rw [proj_detail, min_eq_right (hmn.trans hnk), min_eq_right hnk]

theorem detail_of_fixed (hmn : m ≤ n) {f : ResidueGroup D → ℝ}
    (hf : proj m f = f) : detail m n f = 0 := by
  funext y
  rw [detail, proj_of_fixed_of_le hmn hf, hf, sub_self, Pi.zero_apply]

theorem detail_idem (hmn : m ≤ n) (f : ResidueGroup D → ℝ) :
    detail m n (detail m n f) = detail m n f := by
  funext y
  change proj n (detail m n f) y - proj m (detail m n f) y = _
  rw [proj_detail_eq hmn le_rfl, proj_detail_zero le_rfl hmn, Pi.zero_apply, sub_zero]

/-- Pairing with a detail tests only the same band of the other argument. -/
theorem residueAvg_mul_detail (hmn : m ≤ n) (f g : ResidueGroup D → ℝ) :
    residueAvg D (fun y => f y * detail m n g y) =
      residueAvg D (fun y => detail m n f y * detail m n g y) := by
  rw [detail_self_adjoint m n f (detail m n g), detail_idem hmn]

theorem orthogonal_of_proj {f g : ResidueGroup D → ℝ}
    (hf : proj k f = f) (hg : proj k g = 0) :
    residueAvg D (fun y => f y * g y) = 0 := by
  have h := proj_self_adjoint k f g
  rw [hf, hg] at h
  simpa using h

theorem orthogonal_of_proj_le (hmn : m ≤ n) {f g : ResidueGroup D → ℝ}
    (hf : proj m f = f) (hg : proj n g = 0) :
    residueAvg D (fun y => f y * g y) = 0 :=
  orthogonal_of_proj (proj_of_fixed_of_le hmn hf) hg

theorem detail_orthogonal (hmn : m ≤ n) (hnp : n ≤ p) (hpq : p ≤ q)
    (f g : ResidueGroup D → ℝ) :
    residueAvg D (fun y => detail m n f y * detail p q g y) = 0 :=
  orthogonal_of_proj (proj_detail_eq hmn le_rfl f) (proj_detail_zero hnp hpq g)

/-- The increase of squared norm is the energy of the new band. -/
theorem residueAvg_sq_proj_add_detail (hmn : m ≤ n) (f : ResidueGroup D → ℝ) :
    residueAvg D (fun y => (proj n f y) ^ 2) =
      residueAvg D (fun y => (proj m f y) ^ 2) + residueAvg D (fun y => (detail m n f y) ^ 2) := by
  have ho := orthogonal_of_proj (proj_idem m f) (proj_detail_zero le_rfl hmn f)
  have he : (fun y => (proj n f y) ^ 2) = fun y =>
      (proj m f y) ^ 2 + (detail m n f y) ^ 2 +
      (proj m f y * detail m n f y + proj m f y * detail m n f y) := by
    funext y
    unfold detail
    ring
  rw [he, residueAvg_add, residueAvg_add, residueAvg_add, ho, add_zero, add_zero]

theorem residueAvg_sq_proj_mono (hmn : m ≤ n) (f : ResidueGroup D → ℝ) :
    residueAvg D (fun y => (proj m f y) ^ 2) ≤ residueAvg D (fun y => (proj n f y) ^ 2) := by
  rw [residueAvg_sq_proj_add_detail hmn]
  apply le_add_of_nonneg_right
  simpa using residueAvg_mono (q := D) (fun y => sq_nonneg (detail m n f y))

theorem residueAvg_sq_proj_le (k : ℕ) (f : ResidueGroup D → ℝ) :
    residueAvg D (fun y => (proj k f y) ^ 2) ≤ residueAvg D (fun y => (f y) ^ 2) := by
  rcases le_total k D with hk | hk
  · simpa only [proj_self] using residueAvg_sq_proj_mono hk f
  · rw [proj_eq_of_le hk]

theorem residueAvg_sq_detail_le (hmn : m ≤ n) (f : ResidueGroup D → ℝ) :
    residueAvg D (fun y => (detail m n f y) ^ 2) ≤ residueAvg D (fun y => (f y) ^ 2) := by
  refine le_trans ?_ (residueAvg_sq_proj_le n f)
  rw [residueAvg_sq_proj_add_detail hmn]
  apply le_add_of_nonneg_left
  simpa using residueAvg_mono (q := D) (fun y => sq_nonneg (proj m f y))

end CollatzLocal.Five
end
