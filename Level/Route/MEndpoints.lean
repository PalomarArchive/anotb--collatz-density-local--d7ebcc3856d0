module

public import Level.Route.MDefs

/-! # Endpoint comparisons for the weighted routing estimate

The forward and reverse estimates meet at block ⌊q/24⌋ out of q.
Both comparisons include the logarithmic term of the potential at 1/2.
-/

@[expose] public section

namespace Route.Moment

open Real

/-- Bound the entire potential difference, including the negative log at 1/2. -/
private theorem period_difference {n : ℕ} (hn : 1 < n) (hn' : n ≤ 2 ^ 130) :
    phi (log (P n : ℝ)) - phi (1 / 2) ≤
      21 / 20 * sqrt n + 2 ^ 50 * 100 := by
  have hp : log (P n : ℝ) = ((n - 1 : ℕ) : ℝ) * log 3 := by
    unfold P
    rw [Nat.cast_pow, Nat.cast_ofNat, log_pow]
  have hpos : 0 < log (P n : ℝ) := by
    rw [hp]
    exact mul_pos (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hn)) (log_pos (by norm_num))
  have hsize : log (P n : ℝ) ≤ 11 / 10 * (n : ℝ) := by
    rw [hp, mul_comm (11 / 10 : ℝ)]
    exact mul_le_mul (Nat.cast_le.mpr (Nat.sub_le n 1))
      (by linarith only [log_three_lt_d9]) (log_nonneg (by norm_num)) (Nat.cast_nonneg n)
  have hs : sqrt (log (P n : ℝ)) ≤ 21 / 20 * sqrt n := by
    refine sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [mul_pow, sq_sqrt (Nat.cast_nonneg n)]
    linarith only [hsize, Nat.cast_nonneg (α := ℝ) n]
  have hl : log (log (P n : ℝ)) - log (1 / 2) ≤ 100 := by
    rw [← log_div hpos.ne' (by norm_num)]
    have hnR : (n : ℝ) ≤ 2 ^ 130 := by exact_mod_cast hn'
    calc
      _ ≤ log ((2 : ℝ) ^ 132) := log_le_log (by positivity) (by linarith only [hnR, hsize])
      _ ≤ 100 := by
        rw [log_pow]
        norm_num
        linarith only [log_two_lt_d9]
  unfold phi
  linarith only [hs, hl, sqrt_nonneg (1 / 2)]

/-- The logarithmic allowance is at most seven hundredths of the initial square root. -/
private theorem log_allowance {q : ℕ} (hq : 2 ^ 121 ≤ q) :
    (2 : ℝ) ^ 50 * 100 ≤ 7 / 100 * sqrt q := by
  have hqR : (2 : ℝ) ^ 121 ≤ q := by exact_mod_cast hq
  have h : (2 : ℝ) ^ 50 * 100 * (100 / 7) ≤ sqrt q :=
    le_sqrt_of_sq_le (le_trans (by norm_num) hqR)
  linarith only [h]

/-- Potential distances to the threshold at the two ends of the block interval. -/
theorem endpoints {q : ℕ} (hq : 2 ^ 121 ≤ q) (hq' : q ≤ 2 ^ 122) : Endpoint q := by
  let r := q + 62 * (q / 24)
  let u := q + 62 * q
  have hlarge : 10000 ≤ q := le_trans (by norm_num) hq
  have hs : 0 < sqrt q := sqrt_pos.2 (Nat.cast_pos.mpr (by omega))
  have hrlo : 189 / 100 * sqrt q ≤ sqrt r := by
    have hn : 35721 * q ≤ 10000 * r := by unfold r; omega
    have hc : 35721 * (q : ℝ) ≤ 10000 * (r : ℝ) := by exact_mod_cast hn
    apply le_sqrt_of_sq_le
    rw [mul_pow, sq_sqrt (Nat.cast_nonneg q)]
    linarith only [hc]
  have hrhi : sqrt r ≤ 19 / 10 * sqrt q := by
    have hn : 100 * r ≤ 361 * q := by unfold r; omega
    have hc : 100 * (r : ℝ) ≤ 361 * (q : ℝ) := by exact_mod_cast hn
    refine sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [mul_pow, sq_sqrt (Nat.cast_nonneg q)]
    linarith only [hc]
  have hulo : 79 / 10 * sqrt q ≤ sqrt u := by
    have hn : 6241 * q ≤ 100 * u := by unfold u; omega
    have hc : 6241 * (q : ℝ) ≤ 100 * (u : ℝ) := by exact_mod_cast hn
    apply le_sqrt_of_sq_le
    rw [mul_pow, sq_sqrt (Nat.cast_nonneg q)]
    linarith only [hc]
  have hu : u ≤ 2 ^ 130 := by
    unfold u
    norm_num at hq' ⊢
    omega
  have hdq := period_difference (n := q) (by omega) (le_trans hq' (by norm_num))
  have hdu := period_difference (n := u) (by unfold u; omega) hu
  have ha := log_allowance hq
  change phi (log (P q : ℝ)) < phi (1/2) + 44/31 * (sqrt r - sqrt q) ∧
    phi (log (P u : ℝ)) < phi (1/2) + 44/31 * (sqrt u - sqrt r)
  constructor
  · linarith only [hs, ha, hdq, hrlo]
  · linarith only [hs, ha, hdu, hulo, hrhi]

end Route.Moment
