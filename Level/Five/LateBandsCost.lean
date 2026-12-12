module

public import Level.Five.LateBandsWindow
public import Level.Five.HeadCollision
public import Level.Five.LatePricesBounds

/-!
# Cost of one late band

The fifth powers cost at most the width of the window times the value
at a gap of `0.168 m`. The collision theorem bounds the other factor by
`9 log n`. Squaring once reduces the remaining comparison to a rational
inequality, using `n ≤ 1.04 m` and `log n ≤ log (lateLength j)`.
-/

@[expose] public section

namespace CollatzLocal.Five.LateBands

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime LatePrices

variable {j m n : ℕ}

theorem fifth_sum (hm : 2 ^ 20 ≤ m) (hmn : m < n) (hr : 25 * n ≤ 26 * m) :
    (∑ d ∈ counts n, (1000 / ((m + 1 - d : ℕ) : ℝ)) ^ 5) ≤
      3 * Real.sqrt ((n : ℝ) * Real.log n) * (1000 / (0.168 * (m : ℝ))) ^ 5 := by
  have hm0 : 0 < m := by omega
  calc
    _ ≤ ∑ _d ∈ counts n, (1000 / (0.168 * (m : ℝ))) ^ 5 := by
      refine sum_le_sum fun d hd => pow_le_pow_left₀ (by positivity) ?_ _
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      have hs : 21 * (m : ℝ) ≤ 125 * ((m + 1 - d : ℕ) : ℝ) := by
        exact_mod_cast count_gap hm hmn hr hd
      linarith only [hs]
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (counts_card (hm.trans hmn.le)) (by positivity)

private theorem cost (hm : 0 < m) (hn : 0 < n) (hr : 25 * n ≤ 26 * m)
    (hs : (n : ℝ) ≤ lateLength j) :
    0.00001 ^ 2 * (3 * Real.sqrt ((n : ℝ) * Real.log n) *
        (1000 / (0.168 * (m : ℝ))) ^ 5) * (9 * Real.log n) ≤ 0.14 * g j m ^ 2 := by
  have hh : 25 * (n : ℝ) ≤ 26 * m := by exact_mod_cast hr
  have hn' : (n : ℝ) ≤ 1.04 * m := by linarith only [hh]
  have hl := Real.log_natCast_nonneg n
  have hs0 := LatePrices.log_nonneg j
  have hl' := Real.log_le_log (Nat.cast_pos.mpr hn) hs
  let c : ℝ := (27 * (0.00001 : ℝ) ^ 2 * (1000 / 0.168) ^ 5) ^ 2
  have hc : 0 ≤ c := by unfold c; positivity
  have hnum : c * 1.04 ≤ (0.14 : ℝ) ^ 2 * 384000 ^ 4 := by norm_num [c]
  apply le_of_sq_le_sq _ (by positivity)
  calc
    _ = c * ((n : ℝ) * Real.log n ^ 3) / (m : ℝ) ^ 10 := by
      unfold c
      simp only [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ (n : ℝ) * Real.log n)]
      ring
    _ ≤ c * (1.04 * (m : ℝ) * Real.log (lateLength j) ^ 3) / (m : ℝ) ^ 10 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul hn' (pow_le_pow_left₀ hl hl' 3) (by positivity) (by positivity)) hc)
        (by positivity)
    _ = c * 1.04 * Real.log (lateLength j) ^ 3 / (m : ℝ) ^ 9 := by
      field_simp
    _ ≤ (0.14 ^ 2 * 384000 ^ 4) * Real.log (lateLength j) ^ 3 / (m : ℝ) ^ 9 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hnum (by positivity)) (by positivity)
    _ = (0.14 * g j m ^ 2) ^ 2 := by
      rw [mul_pow (0.14 : ℝ) _, ← pow_mul (g j m), show 2 * 2 = 4 by rfl, g_fourth]
      ring

theorem energy_of_safe {V : Finset BWord} (hm : 2 ^ 20 ≤ m) (hmn : m < n)
    (hr : 25 * n ≤ 26 * m) (hs : (n : ℝ) ≤ lateLength j)
    (hV : V ⊆ safeHeads ((n : ℝ) ^ 2) (headLen n)) :
    ((0.00001 : ℝ) ^ 2 * ∑ d ∈ counts n, (1000 / ((m + 1 - d : ℕ) : ℝ)) ^ 5) *
      (∑ d ∈ counts n, residueAvg n (fun y => headDensity n (headLen n) V d y ^ 2)) ≤
      0.14 * g j m ^ 2 := by
  have hn : (8 : ℝ) ≤ n := by exact_mod_cast (show 8 ≤ n by omega)
  have hcol := head_collision_square (head_size n) hn hV (counts n)
  refine (mul_le_mul_of_nonneg_left hcol
    (mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => by positivity))).trans ?_
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (fifth_sum hm hmn hr) (sq_nonneg _))
    (mul_nonneg (by norm_num) (Real.log_natCast_nonneg n))).trans
    (cost (by omega) (by omega) hr hs)

theorem energy (hm : 2 ^ 20 ≤ m) (hmn : m < n) (hr : 25 * n ≤ 26 * m)
    (hs : (n : ℝ) ≤ lateLength j) :
    ((0.00001 : ℝ) ^ 2 * ∑ d ∈ counts n, (1000 / ((m + 1 - d : ℕ) : ℝ)) ^ 5) *
      (∑ d ∈ counts n, residueAvg n (fun y => headDensity n (headLen n) (kept n) d y ^ 2)) ≤
      0.14 * g j m ^ 2 :=
  energy_of_safe hm hmn hr hs (kept_safe n)

theorem energy_scaled (A : ℝ) (hm : 2 ^ 20 ≤ m) (hmn : m < n) (hr : 25 * n ≤ 26 * m)
    (hs : (n : ℝ) ≤ lateLength j) :
    A ^ 2 * (((0.00001 : ℝ) ^ 2 * ∑ d ∈ counts n, (1000 / ((m + 1 - d : ℕ) : ℝ)) ^ 5) *
      (∑ d ∈ counts n, residueAvg n (fun y => headDensity n (headLen n) (kept n) d y ^ 2))) ≤
      0.14 * (A * g j m) ^ 2 := by
  rw [mul_pow, mul_left_comm (0.14 : ℝ)]
  exact mul_le_mul_of_nonneg_left (energy hm hmn hr hs) (sq_nonneg _)

end CollatzLocal.Five.LateBands
end
