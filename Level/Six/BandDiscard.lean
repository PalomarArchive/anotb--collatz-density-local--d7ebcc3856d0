module

public import Level.Six.BandWindow
public import CollatzPosDens.Renewal.RnHoeffding

/-!
# Probability of excluded heads

The degree window is applied to the fair-bit cube. The offset tail is
charged on that same cube without any conditioning on degree.
-/

@[expose] public section

open Finset

namespace CollatzPosDens.Band6

private noncomputable def outside (b : ℕ) : Finset ℕ :=
  (range (depth b + 1)).filter (fun d => radius b ≤ |(d : ℝ) - depth b / 2|)

private noncomputable def countBad (b : ℕ) : Finset (Finset ℕ) :=
  (outside b).biUnion ((Icc 1 (depth b)).powersetCard)

private noncomputable def offsetBad (b : ℕ) : Finset (Finset ℕ) :=
  (cube b).filter (fun β => 2 ^ shJ b ≤ height β)

private theorem cover (b : ℕ) :
    cube b ⊆ kept b (degrees b) ∪ (countBad b ∪ offsetBad b) := by
  intro β hβ
  have hsub : β ⊆ Icc 1 (depth b) := mem_powerset.1 hβ
  have hcard : #β ≤ depth b := by simpa [Nat.card_Icc] using card_le_card hsub
  have hd : #β ∈ range (depth b + 1) := mem_range.2 (by omega)
  by_cases hY : 2 ^ shJ b ≤ height β
  · exact mem_union_right _ (mem_union_right _ (mem_filter.2 ⟨hβ, hY⟩))
  rcases lt_or_ge |(#β : ℝ) - depth b / 2| (radius b) with h | h
  · exact mem_union_left _ (mem_kept.2 ⟨hβ, mem_filter.2 ⟨hd, h⟩, not_le.1 hY⟩)
  · refine mem_union_right _ (mem_union_left _ ?_)
    exact mem_biUnion.2 ⟨#β, mem_filter.2 ⟨hd, h⟩, mem_powersetCard.2 ⟨hsub, rfl⟩⟩

private theorem offset_bad_le {b : ℕ} (hb : 54000000 ≤ b) :
    ((2 : ℝ) ^ depth b)⁻¹ * #(offsetBad b) ≤ 7 / (b : ℝ) ^ 2 := by
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hpow : (b : ℝ) ^ 2 ≤ 2 ^ shJ b := by
    calc
      _ = (2 : ℝ) ^ (2 * Real.logb 2 b) := by
        rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hb0]
        norm_cast
      _ ≤ (2 : ℝ) ^ (shJ b : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (le_shJ b)
      _ = _ := Real.rpow_natCast _ _
  rw [← inv_pow]
  exact (card_setOffset_ge_le (depth b) (y := (2 : ℝ) ^ shJ b) (by positivity)).trans
    (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith))

private theorem count_bad_card (b : ℕ) :
    #(countBad b) = ∑ d ∈ outside b, (depth b).choose d := by
  have hd : (↑(outside b) : Set ℕ).PairwiseDisjoint ((Icc 1 (depth b)).powersetCard) := by
    intro i _ j _ hne
    exact disjoint_left.2 fun _ hi hj =>
      hne ((mem_powersetCard.1 hi).2.symm.trans (mem_powersetCard.1 hj).2)
  rw [countBad, card_biUnion hd]
  simp [Nat.card_Icc]

private theorem count_bad_le {b : ℕ} (hb : 54000000 ≤ b) :
    ((2 : ℝ) ^ depth b)⁻¹ * #(countBad b) ≤ 2 / (b : ℝ) ^ 2 := by
  obtain ⟨hl, hu⟩ := depth_bounds hb
  have hb' : (54000000 : ℝ) ≤ b := by exact_mod_cast hb
  have hb0 : (0 : ℝ) < b := by linarith
  have hD : (1 : ℝ) ≤ depth b := by linarith
  have hD' : 1 ≤ depth b := by exact_mod_cast hD
  have hD0 : (0 : ℝ) < depth b := by linarith
  have hratio : 2 * Real.log b ≤ 2 * radius b ^ 2 / depth b := by
    rw [le_div_iff₀ hD0, radius_sq]
    have hmul := mul_le_mul_of_nonneg_left hu (Real.log_natCast_nonneg b)
    nlinarith only [hmul, mul_nonneg hb0.le (Real.log_natCast_nonneg b)]
  rw [count_bad_card, Nat.cast_sum, ← div_eq_inv_mul, Finset.sum_div]
  refine (binomial_tail_hoeffding (depth b) hD' (radius b) (Real.sqrt_nonneg _)).trans ?_
  calc
    _ ≤ 2 * Real.exp (-(2 * Real.log b)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg hratio)) (by norm_num)
    _ = _ := by
      rw [Real.exp_neg, show (2 : ℝ) * Real.log b = ((2 : ℕ) : ℝ) * Real.log b by norm_num,
        Real.exp_nat_mul, Real.exp_log hb0, div_eq_mul_inv]

/-- The discarded part has probability at most 9/b². -/
theorem discard {b : ℕ} (hb : 54000000 ≤ b) :
    1 - ((2 : ℝ) ^ depth b)⁻¹ * #(kept b (degrees b)) ≤ 9 / (b : ℝ) ^ 2 := by
  have hc : #(cube b) ≤ #(kept b (degrees b)) + (#(countBad b) + #(offsetBad b)) := by
    refine (card_le_card (cover b)).trans ((card_union_le _ _).trans ?_)
    exact Nat.add_le_add_left (card_union_le _ _) _
  have hc' : (2 : ℝ) ^ depth b ≤
      (#(kept b (degrees b)) : ℝ) + (#(countBad b) + #(offsetBad b)) := by
    rw [cube_card] at hc
    exact_mod_cast hc
  have hw := mul_le_mul_of_nonneg_left hc' (by positivity : 0 ≤ ((2 : ℝ) ^ depth b)⁻¹)
  rw [inv_mul_cancel₀ (by positivity)] at hw
  have hs : 2 / (b : ℝ) ^ 2 + 7 / (b : ℝ) ^ 2 = 9 / (b : ℝ) ^ 2 := by ring
  linarith only [hw, count_bad_le hb, offset_bad_le hb, hs]

end CollatzPosDens.Band6
end
