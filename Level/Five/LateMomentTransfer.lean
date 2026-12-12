module

public import Level.Five.LateMomentDefs

/-!
# Transfer of a bounded nonnegative parent marker

For the upper bound only parents with a nonnegative change of weight
need to be charged. This is a single permitted subfamily in (7).
-/

@[expose] public section
namespace CollatzLocal.Five.LateMoment

open Finset CollatzPosDens.Level.FixedTime LateSchedule LatePrices

variable {t j q : ℕ} {W : Finset BWord}

theorem one_nonneg (t j : ℕ) (u : BWord) : 0 ≤ one t j u :=
  sum_nonneg fun _ _ => rawTerm_nonneg _ _

theorem one_weigh (t j : ℕ) (W : Finset BWord) (hq : hi j ≤ q) :
    weigh t W (groupMass q (block j)) = ∑ u ∈ W, one t j u :=
  weigh_words t W (block_counts row5 (95 + j + 1) hq)

theorem two_weigh (t j : ℕ) (W : Finset BWord) (hq : Q j ≤ q) :
    weigh t W (groupMass q (both j)) = ∑ u ∈ W, two t j u := by
  have hd : ∀ v ∈ both j, ones v ≤ Q j :=
    concat_counts (block_counts row5 (95 + j + 1) le_rfl)
      (block_counts row5 (95 + (j + 1) + 1) le_rfl)
  rw [weigh_words _ _ (fun v hv => (hd v hv).trans hq)]
  refine sum_congr rfl fun u _ => ?_
  rw [both, sum_concat (block_subset _ _)]
  simp only [two, one, block, List.append_assoc]

theorem sum_one (t j : ℕ) : ∑ u ∈ parents j, one t j u = masses t (j + 1) :=
  (family_sum row5 (95 + j) (rawTerm t)).symm

theorem sum_two (t j : ℕ) : ∑ u ∈ parents j, two t j u = masses t (j + 2) :=
  (family_sum row5 (95 + j) (one t (j + 1))).symm.trans (sum_one t (j + 1))

theorem retained_weigh (t j : ℕ) (hq : hi j ≤ q) :
    weigh t (retained j) (groupMass q (block j)) = retainedMass t j :=
  one_weigh t j _ hq

theorem SubfamilyComparison.direct (hs : SubfamilyComparison t) (hw : W ⊆ parents j) :
    |(∑ u ∈ W, two t j u) - ∑ u ∈ W, one t j u| ≤ E j (masses t j) := by
  have hQ : Q j ≤ jointLength j := Nat.add_le_add (high_le_block j) (high_le_block (j + 1))
  have hl : hi j ≤ jointLength j := le_trans (Nat.le_add_right _ _) hQ
  have h := hs j W hw
  rwa [two_weigh t j W hQ, one_weigh t j W hl] at h

theorem SubfamilyComparison.comparison (hs : SubfamilyComparison t)
    (hb : 0.14 ≤ masses t 1) (ha : masses t 0 ≤ 2 * masses t 1) :
    Comparison (masses t) := by
  refine ⟨hb, ha, fun j => ?_⟩
  have h := hs.direct (Subset.refl (parents j))
  rwa [sum_two, sum_one] at h

theorem marker_transfer {ι : Type*} {U : Finset ι} {a b f : ι → ℝ} {c e : ℝ}
    (hc : 0 ≤ c) (hf : ∀ u ∈ U, 0 ≤ f u ∧ f u ≤ c)
    (hs : ∀ W ⊆ U, |(∑ u ∈ W, b u) - ∑ u ∈ W, a u| ≤ e) :
    ∑ u ∈ U, b u * f u ≤ (∑ u ∈ U, a u * f u) + c * e := by
  classical
  let W := U.filter (fun u => a u ≤ b u)
  have hw := (abs_le.mp (hs W (filter_subset _ _))).2
  have hd : ∑ u ∈ U, (b u - a u) * f u ≤ c * e := by
    calc
      _ ≤ ∑ u ∈ U, if a u ≤ b u then c * (b u - a u) else 0 := by
        refine sum_le_sum fun u hu => ?_
        split
        · rw [mul_comm]
          exact mul_le_mul_of_nonneg_right (hf u hu).2 (sub_nonneg.mpr (by assumption))
        · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (by linarith)) (hf u hu).1
      _ = c * ((∑ u ∈ W, b u) - ∑ u ∈ W, a u) := by
        rw [← sum_filter, ← mul_sum, sum_sub_distrib]
      _ ≤ _ := mul_le_mul_of_nonneg_left hw hc
  simp only [sub_mul, sum_sub_distrib] at hd
  linarith only [hd]

theorem SubfamilyComparison.transfer (hs : SubfamilyComparison t) {c : ℝ}
    (hc : 0 ≤ c) (hf : ∀ u ∈ parents j, 0 ≤ excess j u ∧ excess j u ≤ c) :
    ∑ u ∈ parents j, two t j u * excess j u ≤ moment t j + c * E j (masses t j) :=
  marker_transfer hc hf fun _ hw => hs.direct hw

end CollatzLocal.Five.LateMoment
end
