module

public import Level.Five.HeadClip
import Level.Five.ClockLate
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Windows on the late binary heads

At the upper precision `n` expose the ceiling of `1.585 n` bits.
Round the radius up to a whole bit and keep both endpoints. This
still leaves at least `0.168 m` digits at the first conductor above
the lower endpoint `m`.
-/

@[expose] public section

namespace CollatzLocal.Five.LateBands

open Finset CollatzPosDens.Level.FixedTime

noncomputable def headLen (n : ℕ) : ℕ := ⌈1.585 * (n : ℝ)⌉₊

noncomputable def radius (n : ℕ) : ℕ := ⌈Real.sqrt (2 * n * Real.log n)⌉₊

noncomputable def counts (n : ℕ) : Finset ℕ :=
  Icc (winLo (headLen n) (radius n)) (winHi (headLen n) (radius n))

noncomputable def kept (n : ℕ) : Finset BWord :=
  goodHeads ((n : ℝ) ^ 2) (headLen n) (radius n)

theorem kept_subset (n : ℕ) : kept n ⊆ allWords (headLen n) := goodHeads_subset _ _ _

theorem kept_safe (n : ℕ) : kept n ⊆ safeHeads ((n : ℝ) ^ 2) (headLen n) :=
  goodHeads_subset_safe _ _ _

theorem kept_count (n : ℕ) (v : BWord) (hv : v ∈ kept n) : ones v ∈ counts n :=
  mem_Icc.mpr (mem_goodHeads.mp hv).2.2

variable {m n B : ℕ}

theorem headLen_bounds (n : ℕ) :
    1.585 * (n : ℝ) ≤ headLen n ∧ (headLen n : ℝ) < 1.585 * n + 1 :=
  ⟨Nat.le_ceil _, Nat.ceil_lt_add_one (by positivity)⟩

theorem headLen_le (hfit : 1585 * n ≤ 1000 * B) : headLen n ≤ B := by
  apply Nat.ceil_le.mpr
  have h : 1585 * (n : ℝ) ≤ 1000 * B := by exact_mod_cast hfit
  linarith only [h]

theorem head_size (n : ℕ) : 3 ^ n ≤ 2 ^ headLen n := by
  have hh : 317 * n ≤ headLen n * 200 := by
    have h : 317 * (n : ℝ) ≤ headLen n * 200 := by linarith only [(headLen_bounds n).1]
    exact_mod_cast h
  apply (Nat.pow_le_pow_iff_left (by decide : (200 : ℕ) ≠ 0)).mp
  rw [← pow_mul, ← pow_mul, Nat.mul_comm n 200, pow_mul]
  calc
    (3 ^ 200) ^ n ≤ (2 ^ 317) ^ n := Nat.pow_le_pow_left (by decide +kernel) _
    _ ≤ 2 ^ (headLen n * 200) := by rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) hh

private theorem log_lower (hn : 2 ^ 20 ≤ n) : 1 ≤ Real.log n := by
  have h := Real.log_le_log (by positivity) (show (2 : ℝ) ^ 20 ≤ n by exact_mod_cast hn)
  rw [Real.log_pow] at h
  push_cast at h
  linarith only [h, Real.log_two_gt_d9]

private theorem radius_upper (n : ℕ) :
    (radius n : ℝ) < Real.sqrt (2 * n * Real.log n) + 1 :=
  Nat.ceil_lt_add_one (Real.sqrt_nonneg _)

theorem radius_le (hn : 2 ^ 20 ≤ n) : (radius n : ℝ) ≤ 0.006 * n + 1 := by
  have hlog : Real.log ((2 : ℝ) ^ 20) ≤ 14 := by
    rw [Real.log_pow]
    push_cast
    linarith only [Real.log_two_lt_d9]
  have h := late_log_bound (by positivity) (show (2 : ℝ) ^ 20 ≤ n by exact_mod_cast hn)
    (by norm_num) hlog
  refine (radius_upper n).le.trans (add_le_add ?_ le_rfl)
  rw [Real.sqrt_le_left (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n), sq_nonneg (n : ℝ)]

theorem count_le (hn : 2 ^ 20 ≤ n) {d : ℕ} (hd : d ∈ counts n) : 5 * d ≤ 4 * n := by
  have hu := (mem_Icc.mp hd).2
  unfold winHi at hu
  have h : 2 * (d : ℝ) ≤ headLen n + 2 * (radius n : ℝ) := by
    exact_mod_cast (show 2 * d ≤ headLen n + 2 * radius n by omega)
  have hn' : (2 : ℝ) ^ 20 ≤ n := by exact_mod_cast hn
  have he : 5 * (d : ℝ) ≤ 4 * n := by
    linarith only [hn', h, (headLen_bounds n).2, radius_le hn]
  exact_mod_cast he

theorem count_gap (hm : 2 ^ 20 ≤ m) (hmn : m < n) (hr : 25 * n ≤ 26 * m)
    {d : ℕ} (hd : d ∈ counts n) : 21 * m ≤ 125 * (m + 1 - d) := by
  have := count_le (hm.trans hmn.le) hd
  omega

theorem count_depth (hm : 2 ^ 20 ≤ m) (hmn : m < n) (hr : 25 * n ≤ 26 * m) :
    ∀ d ∈ counts n, d + 1158 ≤ m + 1 := by
  intro d hd
  have := count_gap hm hmn hr hd
  omega

theorem counts_card (hn : 2 ^ 20 ≤ n) :
    ((counts n).card : ℝ) ≤ 3 * Real.sqrt ((n : ℝ) * Real.log n) := by
  have hc : (counts n).card ≤ 2 * radius n + 1 := by
    rw [counts, Nat.card_Icc, winLo, winHi]
    omega
  have hc' : ((counts n).card : ℝ) ≤ 2 * (radius n : ℝ) + 1 := by exact_mod_cast hc
  have hx : 0 ≤ (n : ℝ) * Real.log n := mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg n)
  have hs : 30 ≤ Real.sqrt ((n : ℝ) * Real.log n) := by
    apply Real.le_sqrt_of_sq_le
    exact le_trans (le_trans (by norm_num) (show (2 : ℝ) ^ 20 ≤ n by exact_mod_cast hn))
      (le_mul_of_one_le_right (Nat.cast_nonneg n) (log_lower hn))
  have hw : Real.sqrt (2 * n * Real.log n) ≤ 1.45 * Real.sqrt ((n : ℝ) * Real.log n) := by
    rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt hx]
    linarith only [hx]
  linarith only [hc', radius_upper n, hw, hs]

/-- Failure of either the count test or the multiplier test. -/
theorem kept_loss (hn : 2 ^ 20 ≤ n) :
    bmass (allWords (headLen n) \ kept n) ≤ 3 / (n : ℝ) ^ 2 := by
  have hn' : (2 : ℝ) ^ 20 ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith only [hn']
  have hl := Real.log_natCast_nonneg n
  have hH : (0 : ℝ) < headLen n := by linarith only [hn0, (headLen_bounds n).1]
  have hlen : (headLen n : ℝ) ≤ 2 * n := by linarith only [hn', (headLen_bounds n).2]
  have hr : 2 * (n : ℝ) * Real.log n ≤ (radius n : ℝ) ^ 2 := by
    have hc : Real.sqrt (2 * n * Real.log n) ≤ (radius n : ℝ) := Nat.le_ceil _
    have hs := pow_le_pow_left₀ (Real.sqrt_nonneg _) hc 2
    rwa [Real.sq_sqrt (by positivity)] at hs
  have ht : -2 * (radius n : ℝ) ^ 2 / headLen n ≤ -(2 * Real.log n) := by
    rw [div_le_iff₀ hH]
    linarith only [hr, mul_le_mul_of_nonneg_right hlen hl]
  have he := Real.exp_le_exp.mpr ht
  rw [Real.exp_neg, show 2 * Real.log n = Real.log ((n : ℝ) ^ 2) by
    rw [Real.log_pow]; norm_num, Real.exp_log (by positivity)] at he
  refine (goodHeads_omitted_le (by positivity : 0 < (n : ℝ) ^ 2)
    (Nat.cast_pos.mp hH) (radius n)).trans ?_
  rw [one_div, div_eq_mul_inv (3 : ℝ)]
  linarith only [he]

end CollatzLocal.Five.LateBands
end
