module

public import Level.Five.Family
import all Level.Six.SelectorMass
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Two consecutive prefix masses on one residue group

The original clipping argument depends only on block zero. The next
count window discards at most one percent of the fair mass. After
charging 18 percent of the first mass to the second, the mean on the
initial cylinder is still above 0.70.
-/

@[expose] public section
namespace CollatzLocal.Five

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime
open CollatzPosDens.Level.FixedTime.Sched

theorem row5_first : (8763 / 10000 : ℝ) ≤ 3 ^ 8 * bmass row5.F0 := by
  have h := first_clipping (σ := row5) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  exact mean_numeric.trans (mul_le_mul_of_nonneg_left h (by positivity))

theorem row5_window : (0.99 : ℝ) ≤ bmass (row5.blk 1) := by
  have h := one_sub_bmass_window_le (B := row5.B 1) (r := row5.r 1)
    (by decide +kernel) (by decide +kernel)
  have he : Real.exp (-2 * (row5.r 1 : ℝ) ^ 2 / row5.B 1) ≤ Real.exp (-8) := by
    apply Real.exp_le_exp.mpr
    rw [show row5.r 1 = 464 by decide +kernel, show row5.B 1 = 18611 by decide +kernel]
    norm_num
  have hx : 2 ^ 8 ≤ Real.exp 8 := by
    have h₂ : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
    have hn := pow_le_pow_left₀ (by norm_num) h₂ 8
    rwa [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one] at hn
  rw [Real.exp_neg] at he
  have hin := one_div_le_one_div_of_le (by norm_num) hx
  rw [one_div, one_div] at hin
  have he' := he.trans hin
  change 1 - bmass (row5.blk 1) ≤ _ at h
  have hi : (2 ^ 8 : ℝ)⁻¹ = 1 / 256 := by norm_num
  rw [hi] at he'
  linarith only [he', h]

theorem row5_charge :
    (0.70 : ℝ) ≤ 3 ^ 8 * (bmass (row5.fam 1) - 0.18 * bmass (row5.fam 0)) := by
  have h1 : bmass (row5.fam 1) = bmass row5.F0 * bmass (row5.blk 1) := by
    exact family_fair_mass row5 0
  rw [h1]
  change (0.70 : ℝ) ≤ 3 ^ 8 * (bmass row5.F0 * bmass (row5.blk 1) - 0.18 * bmass row5.F0)
  have h0 : 0 ≤ bmass row5.F0 := by unfold bmass; exact sum_nonneg fun _ _ => by positivity
  have h1 := mul_le_mul_of_nonneg_left row5_window h0
  linarith only [h1, row5_first]

structure Initial (σ : Sched) : Prop where
  len0 : σ.B 0 = 177241
  low0 : σ.dminB 0 = 87358
  high0 : σ.dmaxB 0 = 89883
  len1 : σ.B 1 = 18611
  low1 : σ.dminB 1 = 8842
  high1 : σ.dmaxB 1 = 9769
  mean : 0.70 ≤ 3 ^ 8 * (bmass (σ.fam 1) - 0.18 * bmass (σ.fam 0))

theorem initial : Initial row5 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel, row5_charge⟩

namespace Initial
variable {σ : Sched} (hi : Initial σ)
include hi

theorem first_shape {w : BWord} (h : w ∈ σ.fam 0) :
    w.length = 177241 ∧ 87358 ≤ ones w ∧ ones w ≤ 89883 ∧ boff w ≤ 3 / 4 ∧
    prefixResidue 8 (bgeom w) = r6275 := by
  change w ∈ σ.F0 at h
  obtain ⟨hw, hb, -, hp⟩ := mem_filter.mp h
  rw [mem_blk, hi.len0, hi.low0, hi.high0] at hw
  exact ⟨hw.1, hw.2.1, hw.2.2, hb, hp⟩

theorem second_shape {w : BWord} (h : w ∈ σ.blk 1) :
    w.length = 18611 ∧ 8842 ≤ ones w ∧ ones w ≤ 9769 := by
  rwa [mem_blk, hi.len1, hi.low1, hi.high1] at h

omit hi in
theorem second_split {w : BWord} (hw : w ∈ σ.fam 1) :
    ∃ u ∈ σ.fam 0, ∃ v ∈ σ.blk 1, w = u ++ v := by
  change w ∈ σ.fam (0 + 1) at hw
  rw [fam] at hw
  obtain ⟨⟨u, v⟩, huv, rfl⟩ := mem_image.mp hw
  exact ⟨u, (mem_product.mp huv).1, v, (mem_product.mp huv).2, rfl⟩

theorem second_counts {w : BWord} (h : w ∈ σ.fam 1) :
    w.length = 195852 ∧ 96200 ≤ ones w ∧ ones w ≤ 99652 := by
  obtain ⟨u, hu, v, hv, rfl⟩ := second_split h
  obtain ⟨hl, ha, hb, -, -⟩ := hi.first_shape hu
  obtain ⟨hl', ha', hb'⟩ := hi.second_shape hv
  rw [List.length_append, ones_append]
  omega

end Initial

end CollatzLocal.Five
end
