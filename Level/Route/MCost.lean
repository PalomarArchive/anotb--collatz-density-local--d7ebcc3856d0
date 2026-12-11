module

public import Level.Route.MDefs

/-! # Logarithmic comparison of the binary moment bounds -/

@[expose] public section

namespace Route.Moment
open Finset Real

/-- The lift factors cost at most three thousandths after taking logs. -/
private theorem moment_log {d v a p q : ℝ}
    (hv : 999 / 1000 * exp (-d) ≤ v)
    (h : sqrt v * exp a ≤ 1001 / 1000 * exp (-d) * exp p * exp q) :
    d / 2 + a ≤ p + q + 3 / 1000 := by
  have low : -(2 / 1000 : ℝ) ≤ log (999 / 1000) := by
    refine le_trans ?_ (one_sub_inv_le_log_of_pos (by norm_num))
    norm_num
  have high : log (1001 / 1000) ≤ (1 / 1000 : ℝ) := by
    refine le_trans (log_le_sub_one_of_pos (by norm_num)) ?_
    norm_num
  have h' := (mul_le_mul_of_nonneg_right (sqrt_le_sqrt hv) (exp_pos a).le).trans h
  have hlog := log_le_log (by positivity) h'
  rw [log_mul (by positivity) (by positivity), log_sqrt (by positivity),
      log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity)] at hlog
  simp only [log_exp] at hlog
  linarith only [hlog, low, high]

/-- The factor for the truncated geometric series fits a uniform linear cost. -/
private theorem moment_tail {n : ℕ} (hn : Window n) {d g t : ℝ}
    (hd : 1 / 2 ≤ d) (hg : 0 ≤ g) (ht : 0 < t)
    (htn : t * sqrt n = 3 / 2 * sqrt d) :
    45 * g / (60 * t) ≤ 2 ^ 65 * g := by
  have hd' : 1 / 2 ≤ sqrt d := le_sqrt_of_sq_le (by linarith only [hd])
  have hn' : sqrt n ≤ (2 : ℝ) ^ 65 := by
    refine sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have h : (n : ℝ) ≤ 2 ^ 130 := by exact_mod_cast hn.2
    linarith only [h]
  have hmin : (3 / 4 : ℝ) ≤ 2 ^ 65 * t := by
    linarith only [htn, hd', mul_le_mul_of_nonneg_left hn' ht.le]
  apply (div_le_iff₀ (by positivity : 0 < 60 * t)).2
  linarith only [mul_le_mul_of_nonneg_right hmin hg]

/-- Compare the binary moment at the square-root slope, or pay the linear deficit. -/
theorem costBound (hl : Lower) (hu : Upper) : CostBound := by
  intro n hn X hX d g hd hg hv hy
  by_cases hs : 88 * sqrt d / sqrt n ≤ g
  · exact Or.inl hs
  right
  have hn0 : 0 < (n : ℝ) := by
    have h : 0 < n := lt_of_lt_of_le (by norm_num) hn.1
    exact_mod_cast h
  have hd0 : 0 < d := by linarith only [hd]
  let t : ℝ := 3 / 2 * sqrt d / sqrt n
  have ht : 0 < t := by unfold t; positivity
  have htn : t * sqrt n = 3 / 2 * sqrt d :=
    div_mul_cancel₀ _ (by positivity : sqrt n ≠ 0)
  have hsl : g ≤ 60 * t * (44 / 45) := by
    refine (le_of_not_ge hs).trans ?_
    unfold t
    exact le_of_eq (by ring)
  obtain ⟨F, hF, hhit, hupper⟩ := hu (bits n) X t g _ ht hg (by positivity) hsl hy
  have hlog := moment_log hv ((hl (bits n) X hX t ht F hF hhit).trans hupper)
  have hbits : 5 * (bits n : ℝ) ≤ 8 * (n : ℝ) := by
    have hb : 5 * bits n ≤ 8 * n := by
      have h := hn.1
      unfold bits width w
      omega
    exact_mod_cast hb
  have hsq : t ^ 2 * (n : ℝ) = 9 / 4 * d := by
    have he := congrArg (fun x : ℝ => x ^ 2) htn
    rw [mul_pow, mul_pow, sq_sqrt hn0.le, sq_sqrt hd0.le] at he
    linarith only [he]
  have hdecay : -(45 / 100 : ℝ) * d ≤ -(bits n : ℝ) * t ^ 2 / 8 := by
    linarith only [hsq, mul_le_mul_of_nonneg_right hbits (sq_nonneg t)]
  have htail := moment_tail hn hd hg ht htn
  have hbudget : 2 * (extra : ℝ) + 1 + 2 ^ 65 ≤ 44 / 1000 * 2 ^ 105 := by
    norm_num [extra]
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ 105)).2
  linarith only [hlog, hdecay, htail, hd, mul_le_mul_of_nonneg_right hbudget hg]

end Route.Moment
