module

public import Level.Five.MarkedBandDefs
public import Level.Five.FiltersLow
public import Level.Five.CompareBits

/-!
# Projected law with a marker on the full count

A prefix with at least k ones fixes the projected law of every
continuation up to its fair probability. This allows the conditional
mean of the marker on the remaining bits to replace its supremum.
-/

@[expose] public section

namespace CollatzLocal.Five

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime

variable {H V D k L : ℕ} {F : ℕ → ℝ} {C : ℝ} {U : Finset BWord}

private theorem proj_suffix_mean {w : BWord} (hk : k ≤ ones w) (hd : ones w + L ≤ D)
    (hm : (∑ v ∈ allWords L, F (ones w + ones v)) ≤ (2 : ℝ) ^ L * C)
    (y : ResidueGroup D) :
    (∑ v ∈ allWords L, F (ones (w ++ v)) * proj k (bT D 0 (w ++ v) (fun _ => 1)) y) ≤
      C * proj k (bT D 0 w (fun _ => 1)) y := by
  have hp : 0 ≤ proj k (bT D 0 w (fun _ => 1)) y :=
    proj_nonneg _ (bT_nonneg (fun _ => zero_le_one)) y
  calc
    _ = (∑ v ∈ allWords L, F (ones w + ones v)) *
        ((1 / 2 : ℝ) ^ L * proj k (bT D 0 w (fun _ => 1)) y) := by
      rw [sum_mul]
      refine sum_congr rfl fun v hv => ?_
      have hv' := mem_allWords.mp hv
      have hc := (Nat.add_le_add_left ((ones_le_length v).trans_eq hv') (ones w)).trans hd
      rw [ones_append, proj_bT_append hk hc, hv']
    _ ≤ (2 ^ L * C) * ((1 / 2 : ℝ) ^ L * proj k (bT D 0 w (fun _ => 1)) y) :=
      mul_le_mul_of_nonneg_right hm (mul_nonneg (by positivity) hp)
    _ = _ := by rw [mul_mul_mul_comm, ← mul_pow]; norm_num

private theorem proj_good_mean (hu : U ⊆ allWords H) (hk : ∀ w ∈ U, k ≤ ones w)
    (hV : H ≤ V) (hD : V ≤ D) (hC : 0 ≤ C)
    (hm : ∀ w ∈ U, (∑ v ∈ allWords (V - H), F (ones w + ones v)) ≤
      (2 : ℝ) ^ (V - H) * C) (y : ResidueGroup D) :
    proj k (fun z => ∑ w ∈ extend U (V - H), F (ones w) * bT D 0 w (fun _ => 1) z) y ≤
      C * proj k (bits D D) y := by
  have hs : extend U (D - H) ⊆ allWords D := by
    simpa only [Nat.add_sub_of_le (hV.trans hD)] using extend_subset hu (D - H)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (proj_mono k (groupMass_mono hs D) y) hC)
  rw [proj_groupMass_extend hu hk (by omega), proj_groupMass_apply, mul_sum,
    proj_sum k _ (fun w z => F (ones w) * bT D 0 w (fun _ => 1) z)]
  simp_rw [proj_const_mul]
  rw [sum_extend]
  refine sum_le_sum fun w hw => proj_suffix_mean (hk w hw) ?_ (hm w hw) y
  have hc := (ones_le_length w).trans_eq (mem_allWords.mp (hu hw))
  omega

private theorem marked_split (hu : U ⊆ allWords V) (hF : ∀ d, F d ≤ 7) (y : ResidueGroup D) :
    markedBits D V F y ≤ (∑ w ∈ U, F (ones w) * bT D 0 w (fun _ => 1) y) +
      7 * groupMass D (allWords V \ U) y := by
  rw [markedBits, ← sum_sdiff (f := fun w => bT D 0 w (fun _ => 1) y * F (ones w)) hu,
    add_comm, groupMass, mul_sum]
  apply add_le_add
  · exact le_of_eq (sum_congr rfl fun _ _ => mul_comm _ _)
  · refine sum_le_sum fun w _ => ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hF _) (bT_nonneg (fun _ => zero_le_one) y)

/-- The error is the projected law on discarded heads, scaled by seven.
Its mean is independent of the length of the suffix. -/
theorem proj_marked_low (hu : U ⊆ allWords H) (hk : ∀ w ∈ U, k ≤ ones w)
    (hV : H ≤ V) (hD : V ≤ D) (hF : ∀ d, F d ≤ 7) (hC : 0 ≤ C)
    (hm : ∀ w ∈ U, (∑ v ∈ allWords (V - H), F (ones w + ones v)) ≤
      (2 : ℝ) ^ (V - H) * C) :
    ∃ R : ResidueGroup D → ℝ, (∀ y, 0 ≤ R y) ∧
      residueAvg D R = 7 * bmass (allWords H \ U) ∧
      ∀ y, proj k (markedBits D V F) y ≤ C * proj k (bits D D) y + R y := by
  have hs : extend U (V - H) ⊆ allWords V := by
    simpa only [Nat.add_sub_of_le hV] using extend_subset hu (V - H)
  let W := allWords V \ extend U (V - H)
  refine ⟨proj k (fun z => 7 * groupMass D W z), ?_, ?_, ?_⟩
  · exact proj_nonneg k (fun z => mul_nonneg (by norm_num) (groupMass_nonneg W z))
  · have he : W = extend (allWords H \ U) (V - H) := by
      rw [extend_complement hu, Nat.add_sub_of_le hV]
    rw [residueAvg_proj]
    calc
      _ = 7 * residueAvg D (groupMass D W) := by
        rw [residueAvg_def, residueAvg_def, ← mul_sum, mul_left_comm]
      _ = _ := by
        have hw : W ⊆ allWords V := sdiff_subset
        rw [groupMass_mean (fixed_words_counts hw hD), he, bmass_extend]
  · intro y
    have h := proj_mono k (marked_split hs hF) y
    rw [proj_add_apply] at h
    exact h.trans (add_le_add (proj_good_mean hu hk hV hD hC hm y) le_rfl)

end CollatzLocal.Five
end
