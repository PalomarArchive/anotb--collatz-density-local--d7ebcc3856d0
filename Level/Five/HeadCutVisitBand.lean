module

public import Level.Five.HeadCutVisitEnergy
public import Level.Five.LateBandsSum
public import Level.Five.LateBandsCost
public import Level.Five.FiltersLow

/-!
# High frequencies of the terminal visit law

Terms at or below the lower endpoint are fixed by both projections.
For every higher count the exact terminal time includes the common
head. The bound on future visits applies to the retained Fourier sum
and to the mean of the discarded heads.
-/

@[expose] public section
namespace CollatzLocal.Five
open Finset CollatzPosDens CollatzPosDens.Level.FixedTime LateBands

variable {ℓ S : ℝ} {j D m n : ℕ}

theorem proj_visits (D : ℕ) (S ℓ : ℝ) :
    proj (lateH S ℓ) (groupMass D (visits S ℓ)) = groupMass D (visits S ℓ) :=
  proj_groupMass_of_le fun _ hw => (mem_visits.mp hw).2.1

theorem detail_visits (hkm : lateK S ≤ m) (hmn : m ≤ n) :
    detail m n (groupMass D (visits S ℓ)) =
      detail m n (fun y => ∑ i ∈ Ioc m (lateH S ℓ), groupMass D (visitAt ℓ i) y) := by
  have hs : groupMass D (visits S ℓ) =
      fun y => ∑ i ∈ Ioc (lateK S) (lateH S ℓ), groupMass D (visitAt ℓ i) y :=
    funext fun y => sum_visits S ℓ (fun w => bT D 0 w (fun _ => 1) y)
  rw [hs, detail_sum m n _ (fun i => groupMass D (visitAt ℓ i)),
    detail_sum m n _ (fun i => groupMass D (visitAt ℓ i))]
  funext y
  symm
  refine sum_subset ?_ ?_
  · intro i hi
    obtain ⟨hm, he⟩ := mem_Ioc.mp hi
    exact mem_Ioc.mpr ⟨hkm.trans_lt hm, he⟩
  intro i hi hmi
  have him : i ≤ m := le_of_not_gt fun h => hmi (mem_Ioc.mpr ⟨h, (mem_Ioc.mp hi).2⟩)
  have hc : ∀ w ∈ visitAt ℓ i, ones w ≤ m :=
    fun w hw => (mem_visitAt.mp hw).2.1.le.trans him
  rw [detail, proj_groupMass_of_le (fun w hw => (hc w hw).trans hmn),
    proj_groupMass_of_le hc, sub_self]

theorem LateTarget.visit_band (hL : LateTarget (lateLength j) ℓ)
    (hkm : lateK (lateLength j) ≤ m) (hmn : m < n) (hnQ : n ≤ lateH (lateLength j) ℓ)
    (hr : 25 * n ≤ 26 * m) :
    BandBound m n (groupMass (lateLength j) (visits (lateLength j) ℓ))
      (0.14 * (32 * LatePrices.g j m) ^ 2) (32 * (6 / (m : ℝ) ^ 2)) := by
  have hm := (lateK_min hL.start).trans hkm
  have hn : (n : ℝ) ≤ lateLength j := by
    have he := (Nat.cast_le.mpr hnQ).trans hL.indices.2
    exact he.trans (mul_le_of_le_one_left (Nat.cast_nonneg _) (by norm_num))
  have hB (i : ℕ) (hi : i ∈ Ioc m (lateH (lateLength j) ℓ)) :
      headLen n ≤ lateB ℓ i ∧ lateB ℓ i ≤ lateLength j := by
    obtain ⟨hmi, hih⟩ := mem_Ioc.mp hi
    have he : 25 * (n : ℝ) ≤ 26 * m := by exact_mod_cast hr
    refine ⟨hL.head_le (by linarith only [he]) hmi hih, (Nat.cast_le (α := ℝ)).mp ?_⟩
    exact (hL.length_le hih).trans (mul_le_of_le_one_left (Nat.cast_nonneg _) (by norm_num))
  have he := visitMass_energy hL.nonneg hmn.le (Nat.cast_le.mp hn) (kept_subset n)
    (kept_count n) (count_depth hm hmn hr) hB
  rw [mul_assoc (32 ^ 2 : ℝ)] at he
  have he' := he.trans (energy_scaled 32 hm hmn hr hn)
  have hd := (visitMass_discard hL.nonneg (kept n) hB).trans
    (mul_le_mul_of_nonneg_left (kept_loss (hm.trans hmn.le)) (by norm_num))
  refine ((BandBound.of_detail hmn.le _ _ he' hd).congr
    (detail_visits hkm hmn.le).symm).mono le_rfl ?_
  have hm0 : 0 < m := by omega
  calc
    _ = 32 * (6 / (n : ℝ) ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left
      (by norm_num) (by positivity) (pow_le_pow_left₀
        (Nat.cast_nonneg _) (Nat.cast_le.mpr hmn.le) 2)) (by norm_num)

/-- Uniform high-band estimate for the entire terminal law. -/
theorem LateTarget.visit_high (hL : LateTarget (lateLength j) ℓ) :
    BandBound (lateK (lateLength j)) (lateH (lateLength j) ℓ)
      (groupMass (lateLength j) (visits (lateLength j) ℓ))
      ((32 * LatePrices.g j (lateK (lateLength j))) ^ 2)
      (32 * LatePrices.h (lateK (lateLength j))) := by
  exact combine (lateK_min hL.start) hL.indices.1.le (by norm_num)
    (fun _ _ => hL.visit_band)

/-- The absolute-mean allowance used in the numerical terminal comparison. -/
theorem LateTarget.visit_high_33 (hL : LateTarget (lateLength j) ℓ) :
    BandBound (LatePrices.kT j) (lateH (lateLength j) ℓ)
      (groupMass (lateLength j) (visits (lateLength j) ℓ))
      ((32 * LatePrices.g j (LatePrices.kT j)) ^ 2)
      (33 * LatePrices.h (LatePrices.kT j)) :=
  hL.visit_high.mono le_rfl
    (mul_le_mul_of_nonneg_right (by norm_num) (LatePrices.h_nonneg _))

end CollatzLocal.Five
end
