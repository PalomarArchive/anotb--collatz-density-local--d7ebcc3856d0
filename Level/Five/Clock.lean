module

public import Level.FixedTime.Word
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Clock accounting through a routed odd seed

The excess is measured in the binary prefix ending at the seed. Its
budget retains the seed's logarithmic height when converting the
ordinary and accelerated times to logarithms of the source.
-/

@[expose] public section
namespace CollatzLocal.Five

open CollatzPosDens.Level.FixedTime

/-- Binary logarithm of the central growth factor 4/3. -/
noncomputable def clockGamma : ℝ := 2 - L3

theorem clockGamma_log :
    clockGamma * Real.log 2 = 2 * Real.log 2 - Real.log 3 := by
  unfold clockGamma L3 Real.logb
  rw [sub_mul, div_mul_cancel₀ _ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']

theorem clockGamma_bounds : 0.415 < clockGamma ∧ clockGamma < 0.416 := by
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  constructor
  · apply (mul_lt_mul_iff_of_pos_right hp).mp
    rw [clockGamma_log]
    linarith only [Real.log_two_gt_d9, Real.log_three_lt_d9]
  · apply (mul_lt_mul_iff_of_pos_right hp).mp
    rw [clockGamma_log]
    linarith only [Real.log_two_lt_d9, Real.log_three_gt_d9]

theorem clockGamma_pos : 0 < clockGamma :=
  lt_trans (by norm_num) clockGamma_bounds.1

/-- Inequality (18). Here P is the binary logarithm of the ratio of the
source to the seed, τ the seed's binary logarithm, and r its odd count. -/
def ClockBudget (P τ : ℝ) (r : ℕ) (Δ : ℝ) : Prop :=
  2 * max Δ 0 + 1 + clockGamma * r ≤
    0.000000142 * P + (1 - clockGamma / 3) * τ

/-- The two iterates and the numerical hypotheses (25) for a positive odd seed. -/
structure ClockSeed (t r k : ℕ) : Prop where
  odd : Odd t
  lo : 820000000 ≤ Real.logb 2 t
  hi : Real.logb 2 t ≤ 4225000000
  steps : r ≤ 50000000
  cost : (k : ℝ) ≤ Real.logb 2 t + 3 * (r : ℝ)
  ordinary : collatz^[k] t = 1
  accelerated : collatzAccel^[r] t = 1

theorem ClockSeed.large {t r k : ℕ} (h : ClockSeed t r k) : 8 ≤ t := by
  have ht : (0 : ℝ) < t := by exact_mod_cast h.odd.pos
  have h8 : (8 : ℝ) ≤ t := by
    apply (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) (by norm_num) ht).mp
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    norm_num
    linarith only [h.lo]
  exact_mod_cast h8

/-- The affine identity loses at most one bit when bounding the length. -/
theorem clock_length {n t B D : ℕ} (hn : 1 ≤ n) (ht : 2 ≤ t) {θ : ℝ} (hθ : θ ≤ 1)
    (hid : (n : ℝ) * 3 ^ D = ((t : ℝ) - θ) * 2 ^ B) :
    (B : ℝ) ≤ Real.logb 2 ((n : ℝ) / t) + L3 * D + 1 := by
  have ht2 : (2 : ℝ) ≤ t := by exact_mod_cast ht
  have ht0 : (0 : ℝ) < t := by linarith only [ht2]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have he : (2 : ℝ) ^ B * t ≤ 2 * (n * 3 ^ D) := by
    rw [hid]
    have h : (t : ℝ) ≤ 2 * (t - θ) := by linarith only [ht2, hθ]
    linarith only [mul_le_mul_of_nonneg_right h (by positivity : (0 : ℝ) ≤ 2 ^ B)]
  have hx := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) he
  rw [Real.logb_mul (by positivity) ht0.ne', Real.logb_mul (by norm_num) (by positivity),
    Real.logb_mul hn0.ne' (by positivity), Real.logb_pow, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num)] at hx
  rw [Real.logb_div hn0.ne' ht0.ne', L3]
  linarith only [hx]

private theorem clock_log_margin {n : ℕ} (hn : 1 ≤ n) :
    (1 + 0.000000142) * Real.logb 2 n ≤ clockGamma * (3.47606 * Real.log n) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnum : (1 + 0.000000142 : ℝ) ≤ 3.47606 * (clockGamma * Real.log 2) := by
    rw [clockGamma_log]
    linarith only [Real.log_two_gt_d9, Real.log_three_lt_d9]
  rw [Real.logb, ← mul_div_assoc, div_le_iff₀ (Real.log_pos (by norm_num))]
  linarith only [mul_le_mul_of_nonneg_right hnum (Real.log_nonneg hn1)]

/-- The two logarithmic bounds from a binary length, its odd count, and (18). -/
theorem clock_inequalities {n t B D r k : ℕ} (hn : 1 ≤ n) (ht : 1 ≤ t)
    (hB : (B : ℝ) ≤ Real.logb 2 ((n : ℝ) / t) + L3 * D + 1)
    (hk : (k : ℝ) ≤ Real.logb 2 t + 3 * (r : ℝ))
    (hΔ : ClockBudget (Real.logb 2 ((n : ℝ) / t)) (Real.logb 2 t) r
      ((D : ℝ) - (B : ℝ) / 2)) :
    ((D + r : ℕ) : ℝ) ≤ 3.47606 * Real.log n ∧
    ((B + D + k : ℕ) : ℝ) ≤ 10.42818 * Real.log n := by
  set P := Real.logb 2 ((n : ℝ) / t) with hP
  set τ := Real.logb 2 t with hτ
  set Δ := max ((D : ℝ) - (B : ℝ) / 2) 0 with hd
  have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have ht0 : (0 : ℝ) < t := by linarith only [ht1]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hsum : P + τ = Real.logb 2 n := by
    rw [hP, hτ, Real.logb_div hn0.ne' ht0.ne', sub_add_cancel]
  have hτ0 : 0 ≤ τ := Real.logb_nonneg (by norm_num) ht1
  have hd0 : 0 ≤ Δ := by rw [hd]; exact le_max_right _ _
  have hcount : (D : ℝ) - (B : ℝ) / 2 ≤ Δ := by rw [hd]; exact le_max_left _ _
  let C := (P + 2 * Δ + 1) / clockGamma
  have he : clockGamma * C = P + 2 * Δ + 1 := mul_div_cancel₀ _ clockGamma_pos.ne'
  have hD : (D : ℝ) ≤ C := by
    apply (mul_le_mul_iff_of_pos_left clockGamma_pos).mp
    rw [he, clockGamma]
    linarith only [hB, hcount]
  have hBD : (B : ℝ) + D ≤ 3 * C := by
    have hL : 0 ≤ L3 := Real.logb_nonneg (by norm_num) (by norm_num)
    have he' := he
    rw [clockGamma] at he'
    linarith only [hB, hD, hd0, he', mul_le_mul_of_nonneg_left hD hL]
  have hcap : C + r + τ / 3 ≤ 3.47606 * Real.log n := by
    apply (mul_le_mul_iff_of_pos_left clockGamma_pos).mp
    have hlog := clock_log_margin hn
    rw [← hsum] at hlog
    unfold ClockBudget at hΔ
    rw [← hd] at hΔ
    linarith only [he, hΔ, hlog, hτ0]
  push_cast
  constructor
  · linarith only [hD, hcap, hτ0]
  · linarith only [hBD, hcap, hk]

/-- A prefix with both iterates and the length and excess estimates
needed to append the seed. -/
def ClockSource (t r n : ℕ) : Prop :=
  Odd n ∧ ∃ B D : ℕ, collatz^[B + D] n = t ∧ collatzAccel^[D] n = t ∧
    (B : ℝ) ≤ Real.logb 2 ((n : ℝ) / t) + L3 * D + 1 ∧
    ClockBudget (Real.logb 2 ((n : ℝ) / t)) (Real.logb 2 t) r ((D : ℝ) - (B : ℝ) / 2)

/-- Composition of the two actual iterate paths with the same routed seed. -/
theorem ClockSource.reaches {t r k n : ℕ} (hn : ClockSource t r n) (hs : ClockSeed t r k) :
    ReachWithin collatz 1 n ⌊(10.42818 : ℝ) * Real.log n⌋₊ ∧
    ReachWithin collatzAccel 1 n ⌊(3.47606 : ℝ) * Real.log n⌋₊ := by
  obtain ⟨ho, B, D, hm, ha, hB, hΔ⟩ := hn
  obtain ⟨hD, htotal⟩ := clock_inequalities ho.pos hs.odd.pos hB hs.cost hΔ
  constructor
  · refine ⟨B + D + k, Nat.le_floor htotal, ?_⟩
    rw [add_comm, Function.iterate_add_apply, hm, hs.ordinary]
  · refine ⟨D + r, Nat.le_floor hD, ?_⟩
    rw [add_comm, Function.iterate_add_apply, ha, hs.accelerated]

end CollatzLocal.Five
end
