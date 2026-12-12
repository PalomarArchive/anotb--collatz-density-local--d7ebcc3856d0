module

public import Level.Six.Advance
public import Level.Six.Selector
public import Level.Six.Decay
public import Level.Six.Band
public import Level.Six.Window

/-!
# The localized positive-density bound with exponent 64

The last-bit estimate supplies both the initial comparison and
the mean absolute bound needed at the terminal scale.
-/

@[expose] public section

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime

namespace CollatzLocal

theorem initial_band : Band6 := by
  intro a b ha hab hr
  refine band6_of_fourier ?_ ha hab hr
  intro s hs y hy
  have hs₀ := lt_of_lt_of_le (Nat.two_pow_pos _) hs
  rw [mul_comm]
  exact Binary.sign_decay s hs₀ y ((isResidueUnit_iff_isUnit hs₀ y).mp hy)

/-- Removing the common shift gives an ordinary mean absolute change. -/
theorem mean_change {m n : ℕ} (hm : 54000000 ≤ m) (h : m ≤ n) :
    residueAvg n (fun y => |refDensity n y - refDensity m (residueReduction h y)|) ≤
      (2 : ℝ) ^ 47 / (m : ℝ) ^ 2 := by
  let η := 0.038 / ((m : ℝ) / 54000000) ^ 2
  have hpt (y : ResidueGroup n) :
      |refDensity n y - refDensity m (residueReduction h y)| ≤
      refExcess h 0 η y + η := by
    have h0 (z : ResidueGroup 0) : refDensity 0 z = 1 := by simp [refDensity]
    rw [← sub_le_iff_le_add, refExcess, h0, mul_one]
    exact le_max_left _ _
  refine (residueAvg_mono hpt).trans ?_
  rw [residueAvg_add, residueAvg_const]
  refine (add_le_add_left (scale6 initial_band hm h 0) η).trans ?_
  have hm' : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  unfold η
  field_simp
  norm_num

theorem late_smooth : Smooth7 := by
  intro m n hm h
  refine (mean_change (le_trans (by norm_num : 54000000 ≤ 2 ^ 54) hm) h).trans ?_
  exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)

theorem density6 (N : ℕ) :
    ⌊(1 / 2 ^ 2 ^ 64 : ℚ) * N⌋₊ ≤
    #{n ∈ range N | N < 5 * n ∧ Odd n ∧
      ReachWithin collatz 1 n ⌊(10.42818 : ℝ) * Real.log n⌋₊ ∧
      ReachWithin collatzAccel 1 n ⌊(3.47606 : ℝ) * Real.log n⌋₊} := by
  obtain ⟨G, hG, hd, hsel⟩ := selector6 late_smooth
  obtain ⟨v, ho, hv, hl, hu, hpath⟩ :=
    NineRoute.seed rfl G hG (a := 2) (by norm_num) hd
  have hZ := Row6.propagate late_smooth initial_band ho.pos (hsel v hv)
  exact Sched.band_density_of_seed6 (row6_engine late_smooth) ho hl hu hpath (by decide) hZ N

end CollatzLocal
end
