module

public import Level.Five.Clock
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Terminal count windows and the logarithmic budget

Below 2^44 a fixed absolute reserve suffices. The middle range uses
the restricted prefix count. At and above 2^65 the relative error
of the deterministic window is smaller than the clock margin.
-/

@[expose] public section
namespace CollatzLocal.Five

open CollatzPosDens.Level.FixedTime

/-- Upper bounds for twice the excess in the three size ranges. -/
structure ClockRanges (S Δ : ℝ) : Prop where
  start : 2 ^ 28 ≤ S
  small : S < 2 ^ 44 → 2 * Δ ≤ 122 * Real.sqrt S
  middle : 2 ^ 44 ≤ S → S < 2 ^ 65 → 2 * Δ ≤ 170000000 + 7.52 * Real.sqrt S
  large : 2 ^ 65 ≤ S → 2 * Δ ≤ 115 * S / Real.sqrt (2 ^ 65)

private theorem budget_aux {P τ Δ : ℝ} {r : ℕ} (hτ : 820000000 ≤ τ)
    (hr : r ≤ 50000000) (hP : 0 ≤ P) (hΔ : 2 * Δ ≤ 0.000000142 * P + 685000000) :
    ClockBudget P τ r Δ := by
  have hr' : (r : ℝ) ≤ 50000000 := by exact_mod_cast hr
  have hγr : clockGamma * r ≤ 0.416 * 50000000 :=
    mul_le_mul clockGamma_bounds.2.le hr' (Nat.cast_nonneg _) (by norm_num)
  have hres : (1 - 0.416 / 3) * 820000000 ≤ (1 - clockGamma / 3) * τ :=
    mul_le_mul (by linarith only [clockGamma_bounds.2]) hτ (by norm_num)
      (by linarith only [clockGamma_bounds.2])
  have hp : 2 * max Δ 0 ≤ 0.000000142 * P + 685000000 := by
    rcases le_total Δ 0 with h | h
    · rw [max_eq_right h]
      linarith only [hP]
    · rwa [max_eq_left h]
  unfold ClockBudget
  linarith only [hp, hγr, hres]

theorem budget_small {S Δ P τ : ℝ} {r : ℕ} (hτ : 820000000 ≤ τ)
    (hr : r ≤ 50000000) (hP : 0 ≤ P) (hs : S < 2 ^ 44)
    (hΔ : 2 * Δ ≤ 122 * Real.sqrt S) : ClockBudget P τ r Δ := by
  have h : Real.sqrt S ≤ 2 ^ 22 :=
    Real.sqrt_le_iff.mpr ⟨by positivity, hs.le.trans (by norm_num)⟩
  exact budget_aux hτ hr hP (by linarith only [hΔ, h, hP])

theorem budget_middle {S Δ P τ : ℝ} {r : ℕ} (hτ : 820000000 ≤ τ)
    (hr : r ≤ 50000000) (hP : 0.21 * S ≤ P) (hs : 0 ≤ S)
    (hΔ : 2 * Δ ≤ 170000000 + 7.52 * Real.sqrt S) : ClockBudget P τ r Δ := by
  have h : 7.52 * Real.sqrt S ≤ 0.000000142 * (0.21 * S) + 515000000 := by
    linarith only [sq_nonneg (Real.sqrt S - 130000000), Real.sq_sqrt hs,
      Real.sqrt_nonneg S, hs]
  exact budget_aux hτ hr (by linarith only [hP, hs]) (by linarith only [hP, h, hΔ])

theorem budget_large {S Δ P τ : ℝ} {r : ℕ} (hτ : 820000000 ≤ τ)
    (hr : r ≤ 50000000) (hP : 0.21 * S ≤ P) (hs : 0 ≤ S)
    (hΔ : 2 * Δ ≤ 115 * S / Real.sqrt (2 ^ 65)) : ClockBudget P τ r Δ := by
  have h : (2 : ℝ) ^ 32 ≤ Real.sqrt (2 ^ 65) := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (by positivity)]
    norm_num
  have h' : 2 * Δ ≤ 115 * S / 2 ^ 32 :=
    hΔ.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) h)
  exact budget_aux hτ hr (by linarith only [hP, hs]) (by linarith only [hP, h', hs])

/-- Inequality (18) with the seed parameters in (25). -/
theorem ClockRanges.budget {S Δ P τ : ℝ} {r : ℕ} (h : ClockRanges S Δ)
    (hτ : 820000000 ≤ τ) (hr : r ≤ 50000000) (hP : 0.21 * S ≤ P) :
    ClockBudget P τ r Δ := by
  have hs : 0 ≤ S := le_trans (by positivity) h.start
  rcases lt_or_ge S (2 ^ 44) with hl | hl
  · exact budget_small hτ hr (by linarith only [hP, hs]) hl (h.small hl)
  rcases lt_or_ge S (2 ^ 65) with hu | hu
  · exact budget_middle hτ hr hP hs (h.middle hl hu)
  exact budget_large hτ hr hP hs (h.large hu)

/-- For a taller seed the same square bound covers every scale below 2^65. -/
theorem budget_uniform {S Δ P τ : ℝ} {r : ℕ} (hτ : 3740000000 ≤ τ)
    (hr : r ≤ 6000000) (hP : 0.21 * S ≤ P) (hs : 0 ≤ S)
    (hΔ : 2 * Δ ≤ 121000000 + 18.8 * Real.sqrt S) : ClockBudget P τ r Δ := by
  have hr' : (r : ℝ) ≤ 6000000 := by exact_mod_cast hr
  have hγr : clockGamma * r ≤ 0.416 * 6000000 :=
    mul_le_mul clockGamma_bounds.2.le hr' (Nat.cast_nonneg _) (by norm_num)
  have hres : (1 - 0.416 / 3) * 3740000000 ≤ (1 - clockGamma / 3) * τ :=
    mul_le_mul (by linarith only [clockGamma_bounds.2]) hτ (by norm_num)
      (by linarith only [clockGamma_bounds.2])
  have h : 18.8 * Real.sqrt S ≤ 0.000000142 * (0.21 * S) + 3008000000 := by
    linarith only [sq_nonneg (Real.sqrt S - 320000000), Real.sq_sqrt hs, hs]
  unfold ClockBudget
  rcases le_total Δ 0 with hd | hd
  · rw [max_eq_right hd]
    linarith only [hP, hs, hres, hγr]
  · rw [max_eq_left hd]
    linarith only [h, hΔ, hP, hres, hγr]

/-- Count bounds for the common terminal window with the 99652 route. -/
structure UniformRanges (S Δ : ℝ) : Prop where
  start : 2 ^ 31 ≤ S
  short : S < 2 ^ 65 → 2 * Δ ≤ 121000000 + 18.8 * Real.sqrt S
  large : 2 ^ 65 ≤ S → 2 * Δ ≤ 115 * S / Real.sqrt (2 ^ 65)

theorem UniformRanges.budget {S Δ P τ : ℝ} {r : ℕ} (h : UniformRanges S Δ)
    (hτ : 3740000000 ≤ τ) (hr : r ≤ 6000000) (hP : 0.21 * S ≤ P) :
    ClockBudget P τ r Δ := by
  have hs : 0 ≤ S := le_trans (by positivity) h.start
  rcases lt_or_ge S (2 ^ 65) with hu | hu
  · exact budget_uniform hτ hr hP hs (h.short hu)
  exact budget_large (le_trans (by norm_num) hτ) (hr.trans (by norm_num)) hP hs (h.large hu)

/-- Half-width used when cutting off terminal visits. -/
noncomputable def clockWidth (S : ℝ) : ℝ :=
  if S < 2 ^ 44 then 2 * Real.sqrt (S * Real.log S) else 1.1 * Real.sqrt S

/-- The length and last allowed visit index bound the excess of the suffix. -/
theorem appended_excess {B D : ℕ} {S ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (hvisit : ℓ ≤ (B : ℝ) - L3 * D)
    (hD : D ≤ ⌈(ℓ + clockWidth S) / clockGamma⌉₊) :
    2 * ((D : ℝ) - (B : ℝ) / 2) ≤ clockWidth S + clockGamma := by
  have hw : 0 ≤ clockWidth S := by unfold clockWidth; split <;> positivity
  have h : (D : ℝ) < (ℓ + clockWidth S) / clockGamma + 1 :=
    lt_of_le_of_lt (Nat.cast_le.mpr hD)
      (Nat.ceil_lt_add_one (div_nonneg (add_nonneg hℓ hw) clockGamma_pos.le))
  have hd : ((D : ℝ) - 1) * clockGamma ≤ ℓ + clockWidth S :=
    (le_div_iff₀ clockGamma_pos).mp (by linarith only [h])
  unfold clockGamma at hd ⊢
  linarith only [hd, hvisit]

/-- The prefix window and the extra count restriction in the middle range. -/
structure PrefixCounts (S p : ℝ) : Prop where
  start : 2 ^ 28 ≤ S
  window : p ≤ 54 * Real.sqrt S * max 1 (Real.sqrt (S / 2 ^ 65))
  restricted : 2 ^ 44 ≤ S → S < 2 ^ 65 →
    ∃ I : ℝ, I ≤ 1.120001 * 2 ^ 41 ∧ p ≤ 54 * Real.sqrt I + 3.2 * Real.sqrt S

theorem PrefixCounts.ranges {S p Δ : ℝ} (hp : PrefixCounts S p)
    (hΔ : 2 * Δ ≤ 2 * p + clockWidth S + clockGamma) : ClockRanges S Δ := by
  have hs : 0 < S := lt_of_lt_of_le (by positivity) hp.start
  have hroot : 16384 ≤ Real.sqrt S := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt hs.le]
    exact le_trans (by norm_num) hp.start
  have hγ := clockGamma_bounds.2
  have hw := hp.window
  refine ⟨hp.start, ?_, ?_, ?_⟩
  · intro h
    have hZ : Real.sqrt (S / 2 ^ 65) ≤ 1 :=
      Real.sqrt_le_one.mpr ((div_le_one (by positivity)).mpr (h.le.trans (by norm_num)))
    rw [max_eq_left hZ, mul_one] at hw
    rw [clockWidth, ite_eq_left h] at hΔ
    have hlog : Real.log S ≤ 36 := by
      have hb := Real.log_le_log hs h.le
      rw [Real.log_pow] at hb
      push_cast at hb
      linarith only [hb, Real.log_two_lt_d9]
    have hw' : Real.sqrt (S * Real.log S) ≤ 6 * Real.sqrt S := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity, ?_⟩
      rw [mul_pow, Real.sq_sqrt hs.le]
      linarith only [mul_le_mul_of_nonneg_left hlog hs.le]
    linarith only [hw, hw', hΔ, hγ, hroot]
  · intro hl hu
    obtain ⟨I, hI, hcount⟩ := hp.restricted hl hu
    have hi : Real.sqrt I ≤ 1574000 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, hI.trans (by norm_num)⟩
    rw [clockWidth, ite_eq_right (not_lt.mpr hl)] at hΔ
    linarith only [hi, hcount, hΔ, hγ, hroot]
  · intro h
    have hZ : 1 ≤ Real.sqrt (S / 2 ^ 65) :=
      Real.one_le_sqrt.mpr ((one_le_div (by positivity)).mpr h)
    have hm : Real.sqrt S * Real.sqrt (S / 2 ^ 65) = S / Real.sqrt (2 ^ 65) := by
      rw [Real.sqrt_div hs.le, ← mul_div_assoc, Real.mul_self_sqrt hs.le]
    have hr : Real.sqrt S ≤ S / Real.sqrt (2 ^ 65) := by
      rw [← hm]
      exact le_mul_of_one_le_right (Real.sqrt_nonneg _) hZ
    rw [max_eq_right hZ, mul_assoc, hm] at hw
    have h44 : 2 ^ 44 ≤ S := le_trans (by norm_num) h
    rw [clockWidth, ite_eq_right (not_lt.mpr h44)] at hΔ
    rw [mul_div_assoc]
    linarith only [hw, hΔ, hγ, hroot, hr]

/-- Turn a terminal visit into all the inputs to the clock budget. -/
theorem PrefixCounts.after_visit {s d B D : ℕ} {ℓ : ℝ}
    (hp : PrefixCounts (s : ℝ) ((d : ℝ) - (s : ℝ) / 2)) (hℓ : 0 ≤ ℓ)
    (hvisit : ℓ ≤ (B : ℝ) - L3 * D)
    (hD : D ≤ ⌈(ℓ + clockWidth s) / clockGamma⌉₊) :
    ClockRanges (s : ℝ) (((d + D : ℕ) : ℝ) - ((s + B : ℕ) : ℝ) / 2) := by
  apply hp.ranges
  push_cast
  linarith only [appended_excess hℓ hvisit hD]

end CollatzLocal.Five
end
