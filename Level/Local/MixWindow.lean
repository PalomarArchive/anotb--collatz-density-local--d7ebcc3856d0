/-
Parts adapted from CollatzPosDens.Mixing, Copyright (c) 2026 Axiom Math.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Level.Local.Data
public import CollatzPosDens.Mixing.MxShWindowLow
public import CollatzPosDens.Mixing.MxShWindowHigh
public import CollatzPosDens.Mixing.MxShRetained
public import CollatzPosDens.Mixing.MxLog2Bounds
public import CollatzPosDens.Monotone.MoLogSqrt

/-!
# The shell window from level 2^54

Measure level n in units of 2^54. The window length grows at most linearly
in this scale, and the number of shells at most as its square root.
-/

@[expose] public section

open Finset

namespace CollatzPosDens.F7Mix

noncomputable def scale (n : ℕ) : ℝ := (n : ℝ) / 2 ^ 54

theorem one_le_scale {n : ℕ} (hn : 2 ^ 54 ≤ n) : 1 ≤ scale n := by
  rw [scale, le_div_iff₀ (by positivity), one_mul]
  exact_mod_cast hn

private theorem log_eq {n : ℕ} (hn : 2 ^ 54 ≤ n) :
    Real.log n = 54 * Real.log 2 + Real.log (scale n) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [scale, Real.log_div hn0.ne' (by positivity), Real.log_pow]
  push_cast
  ring

theorem width_le {n : ℕ} (hn : 2 ^ 54 ≤ n) :
    (shWidth n : ℝ) ≤ 72 * 2 ^ 27 * scale n + 1 := by
  have hx := one_le_scale hn
  have hx0 : 0 < scale n := by linarith
  have hlog : Real.log n ≤ 40 * scale n := by
    rw [log_eq hn]
    linarith [Real.log_le_sub_one_of_pos hx0, log_two_bounds.2]
  refine (shWidth_lt_sqrt_add_one n).le.trans (add_le_add_left ?_ _)
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  calc
    128 * (n : ℝ) * Real.log n ≤ 128 * (n : ℝ) * (40 * scale n) := by gcongr
    _ = 5120 * 2 ^ 54 * (scale n) ^ 2 := by unfold scale; ring
    _ ≤ (72 * 2 ^ 27 * scale n) ^ 2 := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)

theorem width_small {n : ℕ} (hn : 2 ^ 54 ≤ n) : 21600 * shWidth n ≤ n := by
  have hw := width_le hn
  have hx := one_le_scale hn
  unfold scale at hw hx
  have : 21600 * (shWidth n : ℝ) ≤ n := by linarith
  exact_mod_cast this

theorem low {n : ℕ} (hn : 2 ^ 54 ≤ n) : 1 ≤ shKLo n := by
  have hH := shHeight_lower n
  have hw : (21600 * shWidth n : ℝ) ≤ n := by exact_mod_cast width_small hn
  have hn' : (2 : ℝ) ^ 54 ≤ n := by exact_mod_cast hn
  have hpos : (0 : ℝ) < shKLo n := by linarith [lt_shKLo n]
  exact_mod_cast hpos

theorem high {n : ℕ} (hn : 2 ^ 54 ≤ n) :
    21600 * shKHi n < 17119 * (n : ℤ) + 32400 := by
  have hw : (21600 * shWidth n : ℝ) ≤ n := by exact_mod_cast width_small hn
  have : (21600 * shKHi n : ℝ) < 17119 * (n : ℝ) + 32400 := by
    linarith [shKHi_lt n, shHeight_lt_linear n]
  exact_mod_cast this

noncomputable def window (n : ℕ) : Finset ℕ :=
  Ico (shKLo n).toNat (shKHi n).toNat

theorem window_card {n : ℕ} (hn : 2 ^ 54 ≤ n) :
    (#(window n) : ℝ) ≤ 2 ^ 35 * scale n := by
  have hlen : #(window n) ≤ 2 * shWidth n + 1 := by
    rw [window, Nat.card_Ico, shKLo_eq, shKHi_eq]
    omega
  have hlen' : (#(window n) : ℝ) ≤ 2 * (shWidth n : ℝ) + 1 := by exact_mod_cast hlen
  linarith [width_le hn, one_le_scale hn]

theorem shell_count {n : ℕ} (hn : 2 ^ 54 ≤ n) :
    (shJ n : ℝ) + 1 ≤ 128 * Real.sqrt (scale n) := by
  have hx := one_le_scale hn
  have hx0 : 0 ≤ scale n := by linarith
  have hs : 1 ≤ Real.sqrt (scale n) := by
    rw [Real.le_sqrt zero_le_one hx0]
    simpa using hx
  have hlog := log_le_sqrt hx0
  have hb : 2 * Real.logb 2 n ≤ 108 + 3 * Real.sqrt (scale n) := by
    rw [Real.logb, mul_div_assoc', div_le_iff₀ (by linarith [log_two_bounds.1]), log_eq hn]
    nlinarith [log_two_bounds.1]
  linarith [shJ_lt_add_one n]

theorem index_subset (n : ℕ) : shRetainedIndex n ⊆ window n ×ˢ range (shJ n + 1) := by
  rintro ⟨d, j⟩ hx
  obtain ⟨-, hl, hh, hj⟩ := mem_shRetainedIndex.1 hx
  rw [mem_product, window, mem_Ico, mem_range]
  dsimp
  omega

end CollatzPosDens.F7Mix
end
