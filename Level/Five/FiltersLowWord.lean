module

public import Level.Five.FiltersLaw
public import Level.Five.HeadCollisionDefs
import Level.Five.MarkedStreamDefs
import CollatzPosDens.Mixing.MxPushforward

/-!
# Low digits of a binary transfer

Once a word has at least k ones, its multiplier vanishes modulo
three to the power k. Its transfer is supported on one fiber at k,
so projection there is determined by its mean and its offset alone.
-/

@[expose] public section
namespace CollatzLocal.Five

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime

variable {D a k : ℕ} {w v : BWord}

/-- A density supported over a single residue becomes constant on
that fiber with height equal to its mean times the number of fibers. -/
theorem proj_of_single_fiber (hk : k ≤ D) {r : ResidueGroup k}
    {f : ResidueGroup D → ℝ} (hs : ∀ y, f y ≠ 0 → residueReduction hk y = r)
    (x : ResidueGroup D) :
    proj k f x = if residueReduction hk x = r then 3 ^ k * residueAvg D f else 0 := by
  rw [proj_eq_fiberAvg hk, fiberAvg]
  split
  · rename_i hx
    rw [hx, sum_filter_of_ne (fun y _ hy => hs y hy), residueAvg_def,
      three_zpow_sub_eq_inv hk,
      show (3 : ℝ) ^ D = 3 ^ k * 3 ^ (D - k) by rw [← pow_add, Nat.add_sub_of_le hk]]
    field_simp
  · rename_i hx
    rw [sum_eq_zero, mul_zero]
    intro y hy
    by_contra h
    exact hx (((mem_filter.mp hy).2).symm.trans (hs y h))

private theorem low_power_zero (hk : k ≤ ones w) :
    (3 : ResidueGroup k) ^ ones w = 0 := by
  rw [← Nat.add_sub_of_le hk, pow_add, three_pow_self_residueGroup, zero_mul]

theorem headResidue_append_low (hk : k ≤ ones w) (v : BWord) :
    headResidue k (w ++ v) = headResidue k w := by
  rw [Marked.headResidue_append, low_power_zero hk, zero_mul, zero_mul, add_zero]

/-- The low residue is independent of the input to the transfer. -/
theorem bT_support_low (hk : k ≤ ones w) (hD : k ≤ D) {g : ResidueGroup a → ℝ}
    {y : ResidueGroup D} (hy : bT D a w g y ≠ 0) :
    residueReduction hD y = headResidue k w := by
  by_contra hn
  apply hy
  rw [bT]
  split
  · rename_i hd
    rw [btransfer, sum_eq_zero, mul_zero]
    intro z hz
    exfalso
    apply hn
    have he := congrArg (residueReduction (show k ≤ a + ones w by omega))
      (mem_filter.mp hz).2.symm
    rw [residueReduction_residueReduction, bresMap, map_add, map_mul,
      residueReduction_dyadicRed, residueReduction_dyadicRed, dyadicRed_bwt,
      low_power_zero hk, zero_mul, zero_mul, zero_add] at he
    exact he
  · rfl

theorem proj_bT_low (hk : k ≤ ones w) (hd : a + ones w ≤ D) (g : ResidueGroup a → ℝ)
    (y : ResidueGroup D) :
    proj k (bT D a w g) y =
      if residueReduction (show k ≤ D by omega) y = headResidue k w then
        3 ^ k * (((2 : ℝ) ^ w.length)⁻¹ * residueAvg a g) else 0 := by
  have hD : k ≤ D := by omega
  rw [proj_of_single_fiber hD (r := headResidue k w) (f := bT D a w g)
    (fun _ => bT_support_low hk hD), residueAvg_bT hd]

/-- A transfer with at most k specified digits is already fixed at k.
If its depth exceeds D the transfer is zero by definition. -/
theorem proj_bT_of_le (hk : a + ones w ≤ k) (g : ResidueGroup a → ℝ) :
    proj k (bT D a w g) = bT D a w g := by
  by_cases hd : a + ones w ≤ D
  · have he : bT D a w g = fun y => btransfer w g (residueReduction hd y) := by
      funext y
      rw [bT, dite_eq_left hd]
    rw [he]
    exact proj_of_fixed_of_le hk (proj_of_lift hd _)
  · have he : bT D a w g = fun _ => 0 := by
      funext y
      rw [bT, dite_eq_right hd]
    rw [he, proj_const]

theorem proj_bT_ones (D : ℕ) (w : BWord) :
    proj (ones w) (bT D 0 w (fun _ => 1)) = bT D 0 w (fun _ => 1) :=
  proj_bT_of_le (by omega) _

/-- At exactly the head count the entire inner law is replaced by its mean. -/
theorem proj_bT_inner_mean (hd : a + ones w ≤ D) (g : ResidueGroup a → ℝ) :
    proj (ones w) (bT D a w g) =
      fun y => residueAvg a g * bT D 0 w (fun _ => 1) y := by
  funext y
  rw [← proj_bT_ones D w, proj_bT_low le_rfl hd,
    proj_bT_low le_rfl (show 0 + ones w ≤ D by omega), residueAvg_const]
  split <;> ring

/-- One fixed suffix contributes its full fair weight at all low levels. -/
theorem proj_bT_append (hk : k ≤ ones w) (hd : ones w + ones v ≤ D) :
    proj k (bT D 0 (w ++ v) (fun _ => 1)) =
      fun y => (1 / 2 : ℝ) ^ v.length * proj k (bT D 0 w (fun _ => 1)) y := by
  have hd' : 0 + ones (w ++ v) ≤ D := by rw [zero_add, ones_append]; exact hd
  have hk' : k ≤ ones (w ++ v) := by rw [ones_append]; omega
  funext y
  rw [proj_bT_low hk' hd', proj_bT_low hk (show 0 + ones w ≤ D by omega),
    headResidue_append_low hk, List.length_append, pow_add, mul_inv_rev, residueAvg_const,
    one_div_pow, one_div]
  split <;> ring

theorem proj_bT_append_ones (hd : ones w + ones v ≤ D) :
    proj (ones w) (bT D 0 (w ++ v) (fun _ => 1)) =
      fun y => (1 / 2 : ℝ) ^ v.length * bT D 0 w (fun _ => 1) y := by
  rw [proj_bT_append le_rfl hd, proj_bT_ones]

/-- Without a restriction on the suffix, the capacity test is explicit. -/
theorem proj_bT_append_any (D : ℕ) (w v : BWord) :
    proj (ones w) (bT D 0 (w ++ v) (fun _ => 1)) =
      if ones w + ones v ≤ D then
        fun y => (1 / 2 : ℝ) ^ v.length * bT D 0 w (fun _ => 1) y else 0 := by
  split
  · rename_i hd
    exact proj_bT_append_ones hd
  · rename_i hd
    have hn : ¬ 0 + ones (w ++ v) ≤ D := by rwa [zero_add, ones_append]
    have he : bT D 0 (w ++ v) (fun _ => 1) = fun _ => 0 := by
      funext y
      rw [bT, dite_eq_right hn]
    rw [he, proj_const]
    rfl

end CollatzLocal.Five
end
