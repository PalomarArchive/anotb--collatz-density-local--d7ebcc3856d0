module

public import Level.Five.FiltersLowWord
public import Level.Five.Family
public import Level.Five.HeadCutDefs

/-!
# Low agreement after completing a binary head

Every admissible suffix of length L has projected weight scaled by
two to the power minus L. Summing over all suffixes recovers the
projected head law. The count formulation also allows mixed head lengths.
-/

@[expose] public section
namespace CollatzLocal.Five

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime

variable {D k H L : ℕ} {w : BWord} {V : Finset BWord}

theorem proj_groupMass_apply (k : ℕ) (V : Finset BWord) (y : ResidueGroup D) :
    proj k (groupMass D V) y = ∑ w ∈ V, proj k (bT D 0 w (fun _ => 1)) y :=
  congrFun (proj_sum k V (fun w => bT D 0 w (fun _ => 1))) y

/-- A family supported on counts at most k is visible in full at k. -/
theorem proj_groupMass_of_le (hk : ∀ w ∈ V, ones w ≤ k) :
    proj k (groupMass D V) = groupMass D V := by
  funext y
  rw [proj_groupMass_apply, groupMass]
  refine sum_congr rfl fun w hw => ?_
  rw [proj_bT_of_le (show 0 + ones w ≤ k by rw [zero_add]; exact hk w hw)]

theorem sum_proj_bT_append (hk : k ≤ ones w) (hd : ones w + L ≤ D) (y : ResidueGroup D) :
    (∑ v ∈ allWords L, proj k (bT D 0 (w ++ v) (fun _ => 1)) y) =
      proj k (bT D 0 w (fun _ => 1)) y := by
  calc
    _ = ∑ _v ∈ allWords L, (1 / 2 : ℝ) ^ L * proj k (bT D 0 w (fun _ => 1)) y := by
      refine sum_congr rfl fun v hv => ?_
      have he := mem_allWords.mp hv
      have hD : ones w + ones v ≤ D :=
        (Nat.add_le_add_left ((ones_le_length v).trans_eq he) _).trans hd
      rw [proj_bT_append hk hD, he]
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, card_allWords, Nat.cast_pow, Nat.cast_ofNat,
        ← mul_assoc, ← mul_pow]
      norm_num

/-- The low comparison only needs room for the count plus L suffix bits. -/
theorem proj_groupMass_extend_of_count (hk : ∀ w ∈ V, k ≤ ones w)
    (hd : ∀ w ∈ V, ones w + L ≤ D) :
    proj k (groupMass D (extend V L)) = proj k (groupMass D V) := by
  funext y
  rw [proj_groupMass_apply, sum_extend, proj_groupMass_apply]
  exact sum_congr rfl fun w hw => sum_proj_bT_append (hk w hw) (hd w hw) y

theorem proj_groupMass_extend (hV : V ⊆ allWords H) (hk : ∀ w ∈ V, k ≤ ones w)
    (hd : H + L ≤ D) :
    proj k (groupMass D (extend V L)) = proj k (groupMass D V) := by
  refine proj_groupMass_extend_of_count hk fun w hw => ?_
  exact (Nat.add_le_add_right ((ones_le_length w).trans_eq (mem_allWords.mp (hV hw))) L).trans hd

theorem proj_groupMass_extend_ones (hk : ∀ w ∈ V, ones w = k) (hd : k + L ≤ D) :
    proj k (groupMass D (extend V L)) = groupMass D V := by
  refine (proj_groupMass_extend_of_count (fun w hw => (hk w hw).ge) ?_).trans
    (proj_groupMass_of_le fun w hw => (hk w hw).le)
  intro w hw
  rwa [hk w hw]

end CollatzLocal.Five
end
