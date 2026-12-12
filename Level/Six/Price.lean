module

public import Level.Six.Moment

/-! # The logarithmic price inequality for the nine-letter block -/

@[expose] public section
namespace NineRoute

open Finset Real
open Route (w width bits)
open Route.Moment (volume)

/-- The growth price in a minimizing set controls the logarithmic deficit. -/
def CostBound : Prop :=
  ∀ (n : ℕ), Window n → ∀ (X : Finset ℕ), X ⊆ range (2 ^ bits n) →
    ∀ d g : ℝ, 0 ≤ g →
    999 / 1000 * exp (-d) ≤ volume (bits n) X →
    (∀ r ≤ bits n, volume (bits n) (dest (bits n) X r) ≤
      (1001 / 1000 * exp (-d) * exp (g * (2 * (extra : ℝ) + 1))) * exp (g * r / 7)) →
    d ≤ (g * sqrt n / 7) ^ 2 / 4 + 135 * (g * sqrt n / 7) + 1 / 10

/-- The lift factors cost at most three thousandths after taking logs. -/
private theorem moment_log {d v a p q : ℝ}
    (hv : 999 / 1000 * exp (-d) ≤ v)
    (h : v ^ (4 / 5 : ℝ) * exp a ≤ 1001 / 1000 * exp (-d) * exp p * exp q) :
    d / 5 + a ≤ p + q + 3 / 1000 := by
  have low : -(2 / 1000 : ℝ) ≤ log (999 / 1000) := by
    refine le_trans ?_ (one_sub_inv_le_log_of_pos (by norm_num))
    norm_num
  have high : log (1001 / 1000) ≤ (1 / 1000 : ℝ) := by
    refine le_trans (log_le_sub_one_of_pos (by norm_num)) ?_
    norm_num
  have h' := (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (by positivity) hv (by norm_num : (0 : ℝ) ≤ 4 / 5)) (exp_pos a).le).trans h
  have hlog := log_le_log (by positivity) h'
  rw [log_mul (by positivity) (by positivity), log_rpow (by positivity),
      log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity)] at hlog
  simp only [log_exp] at hlog
  linarith only [hlog, low, high]

private theorem reserve_cost {n : ℕ} (hn : Window n) {g : ℝ} (hg : 0 ≤ g) :
    g * (2 * (extra : ℝ) + 1) ≤ (249 / 10) * (g * sqrt n / 7) := by
  have hs : 22360 ≤ sqrt n := by
    have hn' : (500000000 : ℝ) ≤ n := by exact_mod_cast hn.1
    exact le_sqrt_of_sq_le (le_trans (by norm_num) hn')
  norm_num [extra]
  linarith only [hg, mul_le_mul_of_nonneg_left hs hg]

/-- Choose an exponential price just above the per-mark growth rate. -/
theorem costBound : CostBound := by
  intro n hn X hX d g hg hv hy
  have hn0 : 0 < (n : ℝ) := by
    have h : 0 < n := lt_of_lt_of_le (by norm_num) hn.1
    exact_mod_cast h
  have hs : 0 < sqrt n := Real.sqrt_pos_of_pos hn0
  let Z := g * sqrt n / 7
  let t := g / 7 + 1 / (2 * sqrt n)
  have hgap : g / 7 < t := lt_add_of_pos_right _ (by positivity)
  have ht : 0 < t := lt_of_le_of_lt (by positivity) hgap
  obtain ⟨F, hF, hhit, hupper⟩ := upper (bits n) X t g _ ht hg (by positivity) hgap hy
  have hlog := moment_log hv ((lower (bits n) X hX t ht F hF hhit).trans hupper)
  have htail : (g / 7) / (t - g / 7) = 2 * Z := by
    unfold t Z
    rw [add_sub_cancel_left, div_div_eq_mul_div]
    ring
  rw [htail] at hlog
  have hbits : 5 * (bits n : ℝ) ≤ 8 * (n : ℝ) := by
    have hb : 5 * bits n ≤ 8 * n := by
      have h := hn.1
      unfold bits width w
      omega
    exact_mod_cast hb
  have htn : t * sqrt n = Z + 1 / 2 := by
    unfold t Z
    field_simp
  have hsq := congrArg (fun x : ℝ => x ^ 2) htn
  rw [mul_pow, sq_sqrt hn0.le] at hsq
  have hdecay : -(Z + 1 / 2) ^ 2 / 20 ≤ -(bits n : ℝ) * t ^ 2 / 32 := by
    linarith only [hsq, mul_le_mul_of_nonneg_right hbits (sq_nonneg t)]
  have hcost : g * (2 * (extra : ℝ) + 1) ≤ (249 / 10) * Z := reserve_cost hn hg
  have hz : 0 ≤ Z := by unfold Z; positivity
  change d ≤ Z ^ 2 / 4 + 135 * Z + 1 / 10
  linarith only [hlog, hdecay, hcost, hz]

end NineRoute
