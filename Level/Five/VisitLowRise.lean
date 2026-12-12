module

public import Level.Five.VisitDefs
public import Level.Five.FiltersLow

/-!
# Crossing the terminal count boundary

Immediately before the bit at length B(d), a first shortfall at d
has exactly d - 1 ones. All k low digits are then determined. The
projection of all completions is twice the projection of the visit
obtained by choosing the next bit to be true.
-/

@[expose] public section
namespace CollatzLocal.Five

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime

variable {S k h d : ℕ} {ℓ : ℝ} {w : BWord}

/-- The first shortfall of a nondecreasing integer count is exactly one. -/
private theorem first_shortfall (f : ℕ → ℕ) (hf : Monotone f) (hkh : k < h)
    (hk : k ≤ f k) (hh : f h < h) :
    ∃ d ∈ Ioc k h, f d + 1 = d := by
  have hex : ∃ d : ℕ, k < d ∧ f d < d := ⟨h, hkh, hh⟩
  let d := Nat.find hex
  have hkd : k < d := (Nat.find_spec hex).1
  have hd : f d < d := (Nat.find_spec hex).2
  have hdh : d ≤ h := Nat.find_min' hex ⟨hkh, hh⟩
  have hp : d - 1 ≤ f (d - 1) := by
    by_cases he : d - 1 = k
    · rwa [he]
    exact le_of_not_gt fun he' =>
      Nat.find_min hex (show d - 1 < d by omega) ⟨by omega, he'⟩
  have := hp.trans (hf (Nat.sub_le d 1))
  exact ⟨d, mem_Ioc.mpr ⟨hkd, hdh⟩, by omega⟩

private theorem prefix_count_mono (w : BWord) (ℓ : ℝ) :
    Monotone (fun d => ones (w.take (lateB ℓ d - 1))) := by
  intro i j hij
  have h3 : 0 ≤ L3 := Real.logb_nonneg (by norm_num) (by norm_num)
  have hij' : lateB ℓ i ≤ lateB ℓ j :=
    Nat.ceil_mono (add_le_add_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hij) h3) ℓ)
  have h := congrArg ones (List.take_append_drop (lateB ℓ i - 1) (w.take (lateB ℓ j - 1)))
  rw [ones_append, List.take_take, min_eq_left (Nat.sub_le_sub_right hij' 1)] at h
  exact (Nat.le_add_right _ _).trans_eq h

theorem visit_rise_exists (hkh : k < h)
    (hk : k ≤ ones (w.take (lateB ℓ k - 1))) (hh : ones (w.take (lateB ℓ h - 1)) < h) :
    ∃ d ∈ Ioc k h, ones (w.take (lateB ℓ d - 1)) + 1 = d :=
  first_shortfall _ (prefix_count_mono w ℓ) hkh hk hh

/-- The candidate prefix before the final bit. -/
noncomputable def preVisit (ℓ : ℝ) (d : ℕ) : Finset BWord :=
  (allWords (lateB ℓ d - 1)).filter fun u => ones u + 1 = d

/-- Both choices of the final bit and all remaining suffixes are included. -/
noncomputable def riseAt (S : ℕ) (ℓ : ℝ) (d : ℕ) : Finset BWord :=
  (allWords S).filter fun u => ones (u.take (lateB ℓ d - 1)) + 1 = d

theorem mem_preVisit : w ∈ preVisit ℓ d ↔ w.length = lateB ℓ d - 1 ∧ ones w + 1 = d := by
  rw [preVisit, mem_filter, mem_allWords]

theorem riseAt_eq_extend (hb : lateB ℓ d ≤ S) :
    riseAt S ℓ d = extend (preVisit ℓ d) (S - (lateB ℓ d - 1)) := by
  have hp : preVisit ℓ d ⊆ allWords (lateB ℓ d - 1) := filter_subset _ _
  have hs : lateB ℓ d - 1 ≤ S := by omega
  ext u
  rw [riseAt, mem_filter, mem_extend_iff hp, Nat.add_sub_of_le hs, mem_preVisit, mem_allWords]
  constructor
  · rintro ⟨hl, ho⟩
    exact ⟨hl, by rw [List.length_take, hl, min_eq_left hs], ho⟩
  · exact fun h => ⟨h.1, h.2.2⟩

theorem visitAt_eq_image (hb : 0 < lateB ℓ d) :
    visitAt ℓ d = (preVisit ℓ d).image (fun u => u ++ [true]) := by
  ext u
  rw [mem_visitAt, mem_image]
  constructor
  · rintro ⟨hl, ho, ht⟩
    obtain ⟨v, rfl⟩ := List.getLast?_eq_some_iff.mp ht
    rw [List.length_append, List.length_singleton] at hl
    rw [ones_append, show ones [true] = 1 by rfl] at ho
    exact ⟨v, mem_preVisit.mpr ⟨by omega, ho⟩, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨hl, ho⟩ := mem_preVisit.mp hv
    rw [List.length_append, List.length_singleton, ones_append, show ones [true] = 1 by rfl]
    exact ⟨by omega, ho, List.getLast?_eq_some_iff.mpr ⟨v, rfl⟩⟩

/-- Low projection cannot distinguish the two next-bit choices. -/
theorem proj_riseAt (hkd : k < d) (hb : 0 < lateB ℓ d) (hs : lateB ℓ d ≤ S) :
    proj k (groupMass S (riseAt S ℓ d)) =
      fun y => 2 * proj k (groupMass S (visitAt ℓ d)) y := by
  have hp : preVisit ℓ d ⊆ allWords (lateB ℓ d - 1) := filter_subset _ _
  have hk : ∀ u ∈ preVisit ℓ d, k ≤ ones u := by
    intro u hu
    have := (mem_preVisit.mp hu).2
    omega
  have hcap : lateB ℓ d - 1 + (S - (lateB ℓ d - 1)) ≤ S := by omega
  rw [riseAt_eq_extend hs, proj_groupMass_extend hp hk hcap, visitAt_eq_image hb]
  funext y
  rw [proj_groupMass_apply, proj_groupMass_apply,
    sum_image (fun _ _ _ _ he => List.append_cancel_right he), mul_sum]
  refine sum_congr rfl fun u hu => ?_
  have hd : ones u + ones [true] ≤ S := by
    have := ones_le_length u
    have hl := (mem_preVisit.mp hu).1
    rw [show ones [true] = 1 by rfl]
    omega
  rw [proj_bT_append (hk u hu) hd, List.length_singleton, pow_one]
  ring

theorem LateTarget.proj_riseAt (hL : LateTarget (S : ℝ) ℓ)
    (hd : d ∈ Ioc (lateK S) (lateH S ℓ)) :
    proj (lateK S) (groupMass S (riseAt S ℓ d)) =
      fun y => 2 * proj (lateK S) (groupMass S (visitAt ℓ d)) y := by
  have h3 : 0 ≤ L3 := Real.logb_nonneg (by norm_num) (by norm_num)
  have hb : (0 : ℝ) < lateB ℓ d := by
    linarith only [hL.lo, hL.start, (hL.visit d).1, mul_nonneg h3 (Nat.cast_nonneg d)]
  have hs : (lateB ℓ d : ℝ) ≤ S := by linarith only [hL.start, hL.length_le (mem_Ioc.mp hd).2]
  exact CollatzLocal.Five.proj_riseAt (mem_Ioc.mp hd).1
    (by exact_mod_cast hb) (by exact_mod_cast hs)

end CollatzLocal.Five
end
