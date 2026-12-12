/-
Parts adapted from CollatzPosDens.Mixing, Copyright (c) 2026 Axiom Math.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Level.Local.Data
public import Level.Local.MixComplement
public import Level.Local.MixSlice
public import CollatzPosDens.Mixing.MxOscTelescope

/-!
# Smoothing from cubic Fourier decay

At neighboring levels the oscillation is at most 2^65/n². Splitting a
longer interval after a factor of 1.07 gives the uniform bound 2^68/m².
-/

@[expose] public section

namespace CollatzPosDens
namespace F7Mix

/-- Neighboring levels use one shell cut at the upper level. -/
theorem nearby (hF : Cubic7) {m n : ℕ} (hn : 2 ^ 54 ≤ n) (hmn : m ≤ n)
    (h25 : 25 * n ≤ 27 * m) :
    oscillation hmn (fun y => (refLaw n y).toReal) ≤ (2 : ℝ) ^ 65 / (n : ℝ) ^ 2 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  refine (perturb hn hmn).trans ?_
  calc
    _ ≤ delta n * (2 ^ 26 * scale n) + 15 / (n : ℝ) ^ 2 :=
      add_le_add_left (retained hF hn hmn h25) _
    _ = (2 ^ 53 * 15 ^ 3 + 15) / (n : ℝ) ^ 2 := by
      unfold delta scale
      field_simp
    _ ≤ _ := div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)

private theorem step_cost {m r : ℕ} (hm : 2 ^ 54 ≤ m) (h : 107 * m ≤ 100 * r) :
    mix7 r + (2 : ℝ) ^ 65 / (r : ℝ) ^ 2 ≤ mix7 m := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hr : 107 * (m : ℝ) ≤ 100 * (r : ℝ) := by exact_mod_cast h
  have hs := pow_le_pow_left₀ (by positivity) hr 2
  unfold mix7
  rw [← add_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [hs, sq_nonneg (m : ℝ)]

/-- The step cost absorbs both the induction bound and the local error. -/
theorem chain (hF : Cubic7) {m n : ℕ} (hm : 2 ^ 54 ≤ m) (hmn : m ≤ n) :
    oscillation hmn (fun y => (refLaw n y).toReal) ≤ mix7 m := by
  induction h : n - m using Nat.strong_induction_on generalizing m with
  | _ d ih =>
    by_cases h25 : 25 * n ≤ 27 * m
    · refine (nearby hF (hm.trans hmn) hmn h25).trans ?_
      have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
      unfold mix7
      have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
      exact div_le_div₀ (by norm_num) (by norm_num) (by positivity)
        (pow_le_pow_left₀ hm0.le hmn' 2)
    · set r := (107 * m + 99) / 100
      have hmr : m ≤ r := by omega
      have hrn : r ≤ n := by omega
      have hr := hm.trans hmr
      have hi := ih (n - r) (by omega) hr hrn rfl
      have hl := nearby hF hr hmr (by omega)
      exact (oscillation_refLaw_le_add hmr hrn).trans
        ((add_le_add hi hl).trans (step_cost hm (by omega)))

end F7Mix

/-- Cubic decay at levels from 2^51 implies quadratic smoothing from 2^54. -/
theorem smooth7_of_cubic (hF : Cubic7) : Smooth7 := by
  intro m n hm hmn
  rw [residueAvg_abs_refDensity_sub hmn]
  exact F7Mix.chain hF hm hmn

end CollatzPosDens
end
