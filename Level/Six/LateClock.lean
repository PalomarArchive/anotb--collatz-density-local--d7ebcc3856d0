module

public import Level.Advance.Window

/-!
# Both clocks at a late terminal generation

The offset enters only through `t ≤ 2(t - θ)`. Taking logarithms then
costs a single bit in the upper bound for the length of the word.
-/

@[expose] public section
namespace CollatzPosDens.Level.FixedTime

/-- Ordinary and accelerated time bounds for a source above the seed. -/
theorem clock_localized6 {t s L D r k c : ℕ} (ht : 2 ^ 10 ≤ t) {θ : ℝ} (hθ : θ ≤ 1)
    (hid : (s : ℝ) * 3 ^ D = (t - θ) * 2 ^ L) {Δ : ℝ} (hΔ : (2 * D : ℝ) ≤ L + 2 * Δ)
    (hΔs : Δ ≤ 2 ^ (-24 : ℤ) * Real.logb 2 (s / t)) (hst : (2 : ℝ) ^ c * t ≤ s)
    (hkr : 2 ^ k ≤ 8 ^ r * t) (hc : (1 + r : ℝ) ≤ c / 100000000) :
    ((D + r : ℕ) : ℝ) ≤ 3.47606 * Real.log s ∧ ((L + D + k : ℕ) : ℝ) ≤ 10.42818 * Real.log s := by
  have ht2 : (2 : ℝ) ^ 10 ≤ t := by exact_mod_cast ht
  have ht0 : (0 : ℝ) < t := lt_of_lt_of_le (by positivity) ht2
  have hs0 : (0 : ℝ) < s := lt_of_lt_of_le (by positivity) hst
  set a := Real.log 2 with ha
  set b := Real.log 3 with hb
  have ha1 := Real.log_two_gt_d9
  have ha2 := Real.log_two_lt_d9
  have hb2 := Real.log_three_lt_d9
  rw [← ha] at ha1 ha2
  rw [← hb] at hb2
  set lt := Real.log t with hlt
  set ℓ := Real.log s - lt with hℓ
  have hlt0 : 0 ≤ lt := Real.log_nonneg (by linarith)
  have hL : L * a ≤ ℓ + a + D * b := by
    have hθ' : (t : ℝ) ≤ 2 * (t - θ) := by linarith only [ht2, hθ]
    have h : (2 : ℝ) ^ L * t ≤ 2 * (s * 3 ^ D) := by
      rw [hid]
      linarith only [mul_le_mul_of_nonneg_left hθ' (by positivity : (0 : ℝ) ≤ 2 ^ L)]
    have hlog := Real.log_le_log (by positivity) h
    rw [Real.log_mul (by positivity) ht0.ne', Real.log_mul (by norm_num) (by positivity),
      Real.log_mul hs0.ne' (by positivity), Real.log_pow, Real.log_pow] at hlog
    rw [ha, hb, hℓ, hlt]
    linarith only [hlog]
  -- The accelerated clock.
  have hlogb : Real.logb 2 (s / t) = ℓ / a := by
    rw [Real.logb, Real.log_div hs0.ne' ht0.ne']
  have e24 : (2 : ℝ) ^ (-24 : ℤ) = 1 / 16777216 := by norm_num
  rw [hlogb, e24] at hΔs
  have hΔa : Δ * a ≤ 1 / 16777216 * ℓ := by
    have := mul_le_mul_of_nonneg_right hΔs (by linarith : (0 : ℝ) ≤ a)
    rwa [show 1 / 16777216 * (ℓ / a) * a = 1 / 16777216 * ℓ by
      field_simp] at this
  have hLa : 2 * D * a ≤ L * a + 2 * Δ * a := by
    have := mul_le_mul_of_nonneg_right hΔ (by linarith : (0 : ℝ) ≤ a)
    linarith
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  have hDq : (D : ℝ) * 0.2876820718 ≤ D * (2 * a - b) :=
    mul_le_mul_of_nonneg_left (by linarith) hD0
  have hDb : (D : ℝ) * 0.2876820718 ≤ ℓ * (1 + 2 / 16777216) + a := by
    linarith only [hL, hΔa, hLa, hDq]
  -- The seed cost is small compared with the logarithmic height ratio.
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  have hℓc : (c : ℝ) * a ≤ ℓ := by
    have h := Real.log_le_log (by positivity) hst
    rw [Real.log_mul (by positivity) ht0.ne', Real.log_pow] at h
    rw [hℓ]
    linarith
  have hca : (c : ℝ) * 0.6931471803 ≤ c * a := mul_le_mul_of_nonneg_left ha1.le hc0
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have hlogs : Real.log s = ℓ + lt := by rw [hℓ]; ring
  constructor
  · push_cast
    rw [hlogs]
    linarith only [hDb, hℓc, hca, hlt0, hc, ha2, hr0]
  · push_cast
    rw [hlogs]
    have hka : (k : ℝ) * a ≤ 3 * r * a + lt := by
      have h : ((2 : ℕ) ^ k : ℝ) ≤ ((8 ^ r * t : ℕ) : ℝ) := by exact_mod_cast hkr
      push_cast at h
      have h' := Real.log_le_log (by positivity) h
      rw [Real.log_pow, Real.log_mul (by positivity) ht0.ne', Real.log_pow,
        show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow] at h'
      push_cast at h'
      linarith
    have hDa : (D : ℝ) * a ≤ D * 0.6931471808 := mul_le_mul_of_nonneg_left ha2.le hD0
    have hDb3 : (D : ℝ) * b ≤ D * 1.0986122888 := mul_le_mul_of_nonneg_left hb2.le hD0
    have hra : (r : ℝ) * a ≤ r * 0.6931471808 := mul_le_mul_of_nonneg_left ha2.le hr0
    have hpos : (0 : ℝ) ≤ ℓ + lt := by linarith
    have hRa : 0.6931471803 * (ℓ + lt) ≤ a * (ℓ + lt) := mul_le_mul_of_nonneg_right ha1.le hpos
    have hmain : ((L : ℝ) + D + k) * a ≤ 10.42818 * (ℓ + lt) * a := by
      linarith only [hL, hDb, hℓc, hca, hlt0, hc, ha2, hr0, hka, hDa, hDb3, hra, hRa]
    exact le_of_mul_le_mul_right hmain (by linarith)

end CollatzPosDens.Level.FixedTime
end
