module

public import CollatzPosDens.Mixing.MxShFairBits
public import CollatzPosDens.Mixing.MxShHeadMeasure
public import CollatzPosDens.Mixing.MxShJ
public import CollatzPosDens.Mixing.MxShMultSup

/-!
# Head measures summed over all retained offset shells

At a fixed degree the tail law is common to all shells. Sum the head
measures first so that one collision estimate suffices for the degree.
-/

@[expose] public section

open Finset

namespace CollatzPosDens.Band6

/-- Number of exposed fair bits. -/
noncomputable def depth (b : ℕ) : ℕ := shHeight b - 1

/-- A head is a subset of the first positions. -/
noncomputable def cube (b : ℕ) : Finset (Finset ℕ) := (Icc 1 (depth b)).powerset

noncomputable def height (β : Finset ℕ) : ℝ := (setOffset β : ℝ)

theorem height_nonneg (β : Finset ℕ) : 0 ≤ height β := by
  unfold height
  exact_mod_cast setOffset_nonneg β

noncomputable def residue (b : ℕ) (β : Finset ℕ) : ResidueGroup b :=
  dyadicRed b ⟨setOffset β, setOffset_mem_dyadicRationals β⟩

/-- The heads of degree d with offset below the cutoff. -/
noncomputable def heads (b d : ℕ) : Finset (Finset ℕ) :=
  (range (shJ b + 1)).biUnion (shRetainedHeads b d)

theorem mem_heads {b d : ℕ} {β : Finset ℕ} :
    β ∈ heads b d ↔ β ∈ cube b ∧ #β = d ∧ height β < 2 ^ shJ b := by
  rw [heads, mem_biUnion, cube, mem_powerset]
  constructor
  · rintro ⟨j, hj, hβ⟩
    obtain ⟨hs, hc, hY⟩ := mem_shRetainedHeads.1 hβ
    exact ⟨hs, hc, (lt_two_pow_of_mem_mxShShell hY).trans_le
      (pow_le_pow_right₀ (by norm_num) (Nat.le_of_lt_succ (mem_range.1 hj)))⟩
  · rintro ⟨hs, hc, hY⟩
    obtain ⟨j, hj⟩ := exists_mem_mxShShell (height_nonneg β)
    refine ⟨j, mem_range.2 ?_, mem_shRetainedHeads.2 ⟨hs, hc, hj⟩⟩
    by_contra h
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have hlo := le_of_mem_mxShShell_succ hj
    exact hY.not_ge ((pow_le_pow_right₀ (by norm_num) (show shJ b ≤ i by omega)).trans hlo)

theorem heads_disjoint (b : ℕ) (S : Finset ℕ) :
    (S : Set ℕ).PairwiseDisjoint (heads b) := by
  intro d _ e _ hne
  exact Finset.disjoint_left.2 fun _ hd he =>
    hne ((mem_heads.1 hd).2.1.symm.trans (mem_heads.1 he).2.1)

/-- The retained subset of the cube for a window of degrees. -/
noncomputable def kept (b : ℕ) (S : Finset ℕ) := S.biUnion (heads b)

theorem mem_kept {b : ℕ} {S : Finset ℕ} {β : Finset ℕ} :
    β ∈ kept b S ↔ β ∈ cube b ∧ #β ∈ S ∧ height β < 2 ^ shJ b := by
  rw [kept, mem_biUnion]
  constructor
  · rintro ⟨d, hd, h⟩
    obtain ⟨hs, rfl, hY⟩ := mem_heads.1 h
    exact ⟨hs, hd, hY⟩
  · rintro ⟨hs, hd, hY⟩
    exact ⟨#β, hd, mem_heads.2 ⟨hs, rfl, hY⟩⟩

/-- The aggregated subprobability mass at degree d. -/
noncomputable def gamma (b d : ℕ) (y : ResidueGroup b) : ℝ :=
  ((2 : ℝ) ^ depth b)⁻¹ * #{β ∈ heads b d | residue b β = y}

theorem gamma_eq_sum (b d : ℕ) (y : ResidueGroup b) :
    gamma b d y = ∑ j ∈ range (shJ b + 1), (shHeadMeasure b d j y : ℝ) := by
  let F (j : ℕ) := {β ∈ shRetainedHeads b d j | residue b β = y}
  have hdisj : (↑(range (shJ b + 1)) : Set ℕ).PairwiseDisjoint F := by
    intro i _ j _ hne
    exact Finset.disjoint_left.2 fun _ hi hj =>
      Finset.disjoint_left.1 (disjoint_shRetainedHeads b d hne)
        (mem_filter.1 hi).1 (mem_filter.1 hj).1
  have hset : {β ∈ heads b d | residue b β = y} = (range (shJ b + 1)).biUnion F := by
    ext β
    simp only [mem_filter, heads, mem_biUnion, F]
    constructor
    · rintro ⟨⟨j, hj, hβ⟩, he⟩
      exact ⟨j, hj, hβ, he⟩
    · rintro ⟨j, hj, hβ, he⟩
      exact ⟨⟨j, hj, hβ⟩, he⟩
  rw [gamma, hset, card_biUnion hdisj, Nat.cast_sum, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [shHeadMeasure_def]
  push_cast
  rfl

theorem sum_gamma (b d : ℕ) :
    ∑ y, gamma b d y = ((2 : ℝ) ^ depth b)⁻¹ * #(heads b d) := by
  simp_rw [gamma]
  rw [← mul_sum, ← Nat.cast_sum]
  congr 2
  exact (card_eq_sum_card_fiberwise (f := residue b)
    (t := (univ : Finset (ResidueGroup b))) (fun _ _ => mem_univ _)).symm

theorem sum_sum_gamma (b : ℕ) (S : Finset ℕ) :
    ∑ d ∈ S, ∑ y, gamma b d y = ((2 : ℝ) ^ depth b)⁻¹ * #(kept b S) := by
  simp_rw [sum_gamma]
  rw [← mul_sum, ← Nat.cast_sum, kept, card_biUnion (heads_disjoint b S)]

end CollatzPosDens.Band6
end
