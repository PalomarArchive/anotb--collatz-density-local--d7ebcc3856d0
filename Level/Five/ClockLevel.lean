module

public import Level.Five.ClockWord

/-!
# Finding a common generation for a terminal visit

An overlapping sequence of intervals selects a single parent length for
all its permitted counts. This yields both the suffix target interval and
the lower bound needed in the two-clock estimate.
-/

@[expose] public section
namespace CollatzLocal.Five

open CollatzPosDens.Level.FixedTime

/-- At cutoffs where the rational floor can be positive, the binary walk
has at least this much distance to cover. -/
theorem clock_level_lower {N t M : ℕ} (ht : 0 < t) (hN : (2 : ℝ) ^ M ≤ N) :
    (M : ℝ) - Real.logb 2 t - 2 ≤ clockLevel N t := by
  have ht0 : (0 : ℝ) < t := by exact_mod_cast ht
  have hN0 : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) hN
  have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hN
  have h2 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num)
    (by norm_num : (9 : ℝ) / 4 ≤ 2 ^ 2)
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h1 h2
  push_cast at h2
  rw [clockLevel, Real.logb_div (by positivity) ht0.ne', Real.logb_div hN0.ne' (by norm_num)]
  linarith only [h1, h2]

/-- Select the last generation whose left endpoint does not exceed the target. -/
theorem clock_level_select {S : ℕ → ℕ} {L a b : ℝ} (ha : 0 < a)
    (hinit : a * S 0 ≤ L) (hstep : ∀ j, S j < S (j + 1))
    (hoverlap : ∀ j, a * S (j + 1) ≤ b * S j) :
    ∃ j, a * S j ≤ L ∧ L ≤ b * S j := by
  classical
  have hg : ∀ j : ℕ, j ≤ S j := by
    intro j
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (hstep j))
  have hex : ∃ j, L < a * S (j + 1) := by
    obtain ⟨n, hn⟩ := exists_nat_gt (L / a)
    refine ⟨n, ?_⟩
    rw [mul_comm, ← div_lt_iff₀ ha]
    exact hn.trans_le (Nat.cast_le.mpr ((hg n).trans (hstep n).le))
  set j := Nat.find hex
  have hhi : L < a * S (j + 1) := Nat.find_spec hex
  refine ⟨j, ?_, hhi.le.trans (hoverlap j)⟩
  rcases Nat.eq_zero_or_pos j with h | h
  · rwa [h]
  have hmin := le_of_not_gt (Nat.find_min hex (show j - 1 < j by omega))
  rwa [show j - 1 + 1 = j by omega] at hmin

/-- With growth at most 1.120001 the intervals in §8 overlap. -/
theorem clock_level_reachable {S : ℕ → ℕ} {N t M : ℕ} (ht : 0 < t)
    (hN : (2 : ℝ) ^ M ≤ N)
    (hinit : 0.2243 * (S 0 : ℝ) ≤ (M : ℝ) - Real.logb 2 t - 2)
    (hstep : ∀ j, S j < S (j + 1))
    (hgrowth : ∀ j, (S (j + 1) : ℝ) ≤ 1.120001 * S j) :
    ∃ j, 0.2243 * S j ≤ clockLevel N t ∧ clockLevel N t ≤ 0.2517 * S j := by
  refine clock_level_select (by norm_num) (hinit.trans (clock_level_lower ht hN)) hstep ?_
  intro j
  linarith only [hgrowth j, Nat.cast_nonneg (α := ℝ) (S j)]

theorem clock_level_for_seed {N t r k : ℕ} {S : ℕ → ℕ} (hs : ClockSeed t r k)
    (hN : (2 : ℝ) ^ (2 ^ 32 : ℕ) ≤ N) (h0 : (S 0 : ℝ) ≤ 1.120001 * 2 ^ 28)
    (hstep : ∀ j, S j < S (j + 1))
    (hgrowth : ∀ j, (S (j + 1) : ℝ) ≤ 1.120001 * S j) :
    ∃ j, 0.2243 * S j ≤ clockLevel N t ∧ clockLevel N t ≤ 0.2517 * S j := by
  apply clock_level_reachable hs.odd.pos hN _ hstep hgrowth
  push_cast
  linarith only [hs.hi, h0]

theorem clock_level_margin {L S : ℝ} (hs : 2 ^ 28 ≤ S) (hL : 0.2243 * S ≤ L) :
    0.21 * S + 1 ≤ L := by linarith only [hs, hL]

/-- The deterministic count window has relative radius at most 54/16384. -/
theorem clock_window_relative {S p : ℝ} (hs : 2 ^ 28 ≤ S)
    (hw : p ≤ 54 * Real.sqrt S * max 1 (Real.sqrt (S / 2 ^ 65))) :
    p ≤ 54 / 16384 * S := by
  have hs0 : 0 ≤ S := le_trans (by positivity) hs
  have hdiv : Real.sqrt S * max 1 (Real.sqrt (S / 2 ^ 65)) ≤ S / 16384 := by
    rcases le_total (Real.sqrt (S / 2 ^ 65)) 1 with h | h
    · rw [max_eq_left h, mul_one]
      have hr : 16384 ≤ Real.sqrt S := by
        apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
        rw [Real.sq_sqrt hs0]
        exact le_trans (by norm_num) hs
      have hsq := mul_le_mul_of_nonneg_right hr (Real.sqrt_nonneg S)
      rw [Real.mul_self_sqrt hs0] at hsq
      linarith only [hsq]
    · rw [max_eq_right h, Real.sqrt_div hs0, ← mul_div_assoc, Real.mul_self_sqrt hs0]
      refine div_le_div_of_nonneg_left hs0 (by norm_num) ?_
      apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
      rw [Real.sq_sqrt (by positivity)]
      norm_num
  linarith only [hdiv, hw]

theorem clock_parent_window {S : ℝ} {d : ℕ} (hs : 2 ^ 28 ≤ S)
    (hw : |(d : ℝ) - S / 2| ≤ 54 * Real.sqrt S * max 1 (Real.sqrt (S / 2 ^ 65))) :
    0.202 * S ≤ S - d * L3 ∧ S - d * L3 ≤ 0.2133 * S := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp (clock_window_relative hs hw)
  have hl : 1.584 ≤ L3 := by
    have h := clockGamma_bounds.2
    unfold clockGamma at h
    linarith only [h]
  have hh : L3 ≤ 1.585 := by
    have h := clockGamma_bounds.1
    unfold clockGamma at h
    linarith only [h]
  constructor
  · linarith only [hs, hhi, mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg d)]
  · linarith only [hs, hlo, mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg d)]

/-- The terminal target lies in the required interval for every permitted count. -/
theorem clock_visit_level {L S : ℝ} {d : ℕ}
    (hL : 0.2243 * S ≤ L) (hU : L ≤ 0.2517 * S) (hs : 2 ^ 28 ≤ S)
    (hw : |(d : ℝ) - S / 2| ≤ 54 * Real.sqrt S * max 1 (Real.sqrt (S / 2 ^ 65))) :
    0.011 * S ≤ L - (S - d * L3) ∧ L - (S - d * L3) ≤ 0.050 * S := by
  obtain ⟨hlo, hhi⟩ := clock_parent_window hs hw
  constructor <;> linarith only [hL, hU, hs, hlo, hhi]

end CollatzLocal.Five
end
