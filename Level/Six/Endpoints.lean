module

public import Level.Six.Iteration

/-! # Numerical endpoints for nine-letter blocks at the initial precision -/

@[expose] public section
namespace NineRoute

open Route (P)
open Real

private theorem initial_cost : phi 32 - phi (1 / 2) ≤ 668 := by
  have hs : sqrt (32 - 1 / 10) ≤ 6 := sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hl : log (32 - 1 / 10) - log (1 / 2 - 1 / 10) ≤ 4.9 := by
    rw [← log_div (by norm_num) (by norm_num)]
    refine (log_le_log (by norm_num) (show (32 - 1 / 10 : ℝ) / (1 / 2 - 1 / 10)
      ≤ (2 : ℝ) ^ 7 by norm_num)).trans ?_
    rw [log_pow]
    norm_num
    linarith only [log_two_lt_d9]
  unfold phi
  linarith only [hs, hl, sqrt_nonneg (1 / 2 - 1 / 10)]

private theorem terminal_cost {n : ℕ} (hn : 1 < n) (hn' : n ≤ 7000000000) :
    phi (log (P n : ℝ)) - phi (1 / 2) ≤ 21 / 20 * sqrt n + 3375 := by
  have hp : log (P n : ℝ) = ((n - 1 : ℕ) : ℝ) * log 3 := by
    unfold P
    rw [Nat.cast_pow, Nat.cast_ofNat, log_pow]
  have hpos : 0 < log (P n : ℝ) - 1 / 10 := by
    rw [hp]
    have h1 : (1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hn
    nlinarith only [h1, log_three_gt_d9]
  have hsize : log (P n : ℝ) ≤ 11 / 10 * (n : ℝ) := by
    rw [hp, mul_comm (11 / 10 : ℝ)]
    exact mul_le_mul (Nat.cast_le.mpr (Nat.sub_le n 1))
      (by linarith only [log_three_lt_d9]) (log_nonneg (by norm_num)) (Nat.cast_nonneg n)
  have hs : sqrt (log (P n : ℝ) - 1 / 10) ≤ 21 / 20 * sqrt n := by
    refine sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [mul_pow, sq_sqrt (Nat.cast_nonneg n)]
    linarith only [hsize, Nat.cast_nonneg (α := ℝ) n]
  have hl : log (log (P n : ℝ) - 1 / 10) - log (1 / 2 - 1 / 10) ≤ 25 := by
    rw [← log_div hpos.ne' (by norm_num)]
    have hnR : (n : ℝ) ≤ 7000000000 := by exact_mod_cast hn'
    calc
      _ ≤ log ((2 : ℝ) ^ 35) := by
        apply log_le_log (by positivity)
        apply (div_le_iff₀ (by norm_num)).2
        linarith only [hnR, hsize]
      _ ≤ 25 := by
        rw [log_pow]
        norm_num
        linarith only [log_two_lt_d9]
  unfold phi
  linarith only [hs, hl, sqrt_nonneg (1 / 2 - 1 / 10)]

/-- Meet after 2,240,600 blocks. The final precision is 6,100,033,500. -/
theorem endpoints {q j k : ℕ} (hq : q = 504135000) (hj : j = 2240600)
    (hk : k = 621766500) : Endpoint q j k := by
  have hq' : sqrt (q : ℝ) ≤ 22453 := by
    rw [hq]
    exact sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hj₁ : 22897 ≤ sqrt ((q + 9 * j : ℕ) : ℝ) := by
    rw [hq, hj]
    exact (le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have hj₂ : sqrt ((q + 9 * j : ℕ) : ℝ) ≤ 22898 := by
    rw [hq, hj]
    exact sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hk₁ : 78102 ≤ sqrt ((q + 9 * k : ℕ) : ℝ) := by
    rw [hq, hk]
    exact (le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have hc := terminal_cost (n := q + 9 * k) (by omega) (by omega)
  unfold Endpoint climb
  constructor
  · linarith only [initial_cost, hq', hj₁]
  · linarith only [hc, hj₂, hk₁]

end NineRoute
