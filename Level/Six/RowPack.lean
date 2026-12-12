module

public import Level.Six.RowClock

/-!
# Packing, terminal lengths and reachability

All comparisons with powers of three are made on the logarithmic scale.
The factor 1.585 bounds log₂ 3 from above. The overlap argument also
uses its lower bound 1.584 for the next block's minimum number of ones.
-/

@[expose] public section

open Finset

namespace CollatzPosDens.Level.FixedTime.Row6

theorem dminB_lower (j : ℕ) :
    0.059949 * s j ≤ (row6.dminB (j+1) : ℝ) := by
  have h : row6.B (j+1) ≤ 2 * row6.dminB (j+1) + 2 * row6.r (j+1) := by
    unfold Sched.dminB winLo
    omega
  have h' : (row6.B (j+1) : ℝ) ≤ 2 * (row6.dminB (j+1) : ℝ) + 2 * row6.r (j+1) := by
    exact_mod_cast h
  linarith only [h', (B_bounds j).1, r_upper j, U_le j, s_pos j]

theorem dmaxB_upper (j : ℕ) :
    (row6.dmaxB (j+1) : ℝ) ≤ 0.060051 * s j := by
  have h : 2 * row6.dmaxB (j+1) ≤ row6.B (j+1) + 2 * row6.r (j+1) := by
    unfold Sched.dmaxB winHi
    omega
  have h' : 2 * (row6.dmaxB (j+1) : ℝ) ≤ (row6.B (j+1) : ℝ) + 2 * row6.r (j+1) := by
    exact_mod_cast h
  linarith only [h', (B_bounds j).2, r_upper j, U_le j, s_pos j]

theorem k_lower (j : ℕ) : 0.0599 * s j ≤ (row6.k j : ℝ) := by
  rw [k_eq]
  linarith only [dminB_lower j, s_pos j]

theorem k_upper (j : ℕ) : (row6.k j : ℝ) ≤ 0.0601 * s j := by
  have h : (row6.dminB (j+1) : ℝ) ≤ row6.dmaxB (j+1) := by
    exact_mod_cast dminB_le_dmaxB (j+1)
  rw [k_eq]
  linarith only [h, dmaxB_upper j, s_pos j]

theorem gate (j : ℕ) (hj : 216 ≤ j) : 2^54 ≤ row6.k j := by
  have h : (2 : ℝ)^54 ≤ row6.k j := by linarith only [s_late j hj, k_lower j]
  exact_mod_cast h

theorem dT_bounds (j : ℕ) :
    0.064 * s j ≤ row6.dT j ∧ (row6.dT j : ℝ) ≤ 0.064001 * s j := by
  have h1 : 8 * height j ≤ 125 * row6.dT j := by
    change 8 * height j ≤ 125 * ((8 * height j + 124) / 125)
    omega
  have h2 : 125 * row6.dT j ≤ 8 * height j + 124 := by
    change 125 * ((8 * height j + 124) / 125) ≤ _
    omega
  have h3 : 8 * s j ≤ 125 * (row6.dT j : ℝ) := by unfold s; exact_mod_cast h1
  have h4 : 125 * (row6.dT j : ℝ) ≤ 8 * s j + 124 := by unfold s; exact_mod_cast h2
  constructor <;> linarith only [h3, h4, s_ge j]

theorem pow_pack {f c a : ℕ} (h : (f : ℝ) * 1.585 + c ≤ a) :
    3^f * 2^c ≤ 2^a := by
  apply three_pow_mul_two_pow_le
  linarith only [h, mul_le_mul_of_nonneg_left L3_lt.le (Nat.cast_nonneg (α := ℝ) f)]

/-- Bounds for the combined precision of the next two blocks. -/
theorem two_lower (j : ℕ) :
    0.127 * s j ≤ (row6.dminB (j+1) : ℝ) + row6.dminB (j+2) := by
  linarith only [dminB_lower j, dminB_lower (j+1), s_lower j, s_pos j]

theorem two_upper (j : ℕ) :
    (row6.dmaxB (j+1) : ℝ) + row6.dmaxB (j+2) ≤ 0.1274 * s j := by
  linarith only [dmaxB_upper j, dmaxB_upper (j+1), s_upper j, s_pos j]

theorem prefix_pack (j : ℕ) {Q : ℕ} (hQ : (Q : ℝ) ≤ 0.1274 * s j) :
    3^(Q + row6.dmaxF j) * 2^40 ≤ 2^row6.S j := by
  apply pow_pack
  push_cast
  rw [s_eq]
  linarith only [hQ, dmax_small j, s_ge j]

theorem two_pack (j : ℕ) :
    3^(row6.dmaxB (j+1) + row6.dmaxB (j+2) + row6.dmaxF j) * 2^40 ≤ 2^row6.S j := by
  apply prefix_pack
  rw [Nat.cast_add]
  exact two_upper j

theorem offTail (j : ℕ) :
    3^(row6.dmaxF j + row6.B (j+1)) * 2^(101+j) ≤ 2^(row6.S j + row6.B (j+1)) := by
  apply pow_pack
  push_cast
  rw [s_eq]
  have hj := t_le_x j
  unfold t x at hj
  linarith only [hj, dmax_small j, (B_bounds j).2, s_ge j]

theorem lmax_eq (j : ℕ) : row6.lmax j = 0.026 * s j := rfl
theorem zeta_eq (j : ℕ) : row6.zeta j = 40 * U j := rfl

theorem mT_eq (j : ℕ) : (row6.mT j : ℝ) = 150 * t j := by
  change ((150 + j : ℕ) : ℝ) = _
  unfold t
  push_cast
  ring

theorem lmax_ge (j : ℕ) : 1 ≤ row6.lmax j := by
  rw [lmax_eq]
  linarith only [s_ge j]

theorem zeta_le (j : ℕ) : row6.zeta j ≤ row6.lmax j / mu := by
  rw [zeta_eq, lmax_eq, le_div_iff₀ mu_pos]
  have h := mul_le_mul_of_nonneg_left mu_lt.le (U_nonneg j)
  linarith only [h, U_le j, s_pos j]

theorem lam_upper (j : ℕ) : row6.lmax j / mu ≤ 0.126 * s j := by
  rw [lmax_eq, div_le_iff₀ mu_pos]
  linarith only [mul_le_mul_of_nonneg_left mu_gt.le (s_pos j).le, s_pos j]

theorem hoeff (j : ℕ) :
    L3 * √((row6.mT j : ℝ) * Real.log 2 * (row6.lmax j / mu)) ≤
      mu * row6.zeta j - mu - row6.mT j := by
  rw [mT_eq, zeta_eq]
  have hlog : Real.log 2 ≤ 0.7 := by linarith only [Real.log_two_lt_d9]
  have hm : 150 * t j * Real.log 2 ≤ 105 * t j := by
    linarith only [mul_le_mul_of_nonneg_left hlog (t_pos j).le]
  have hlam : 0 ≤ row6.lmax j / mu :=
    div_nonneg (by linarith only [lmax_ge j]) mu_pos.le
  have hu := U_nonneg j
  have hsq : √(150 * t j * Real.log 2 * (row6.lmax j / mu)) ≤ 4 * U j := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, U_sq]
    have hp := mul_le_mul hm (lam_upper j) hlam (mul_nonneg (by norm_num) (t_pos j).le)
    linarith only [hp, mul_nonneg (s_pos j).le (t_pos j).le]
  have h := mul_le_mul L3_lt.le hsq (Real.sqrt_nonneg _) (by norm_num)
  linarith only [h, mul_le_mul_of_nonneg_right mu_gt.le hu, mu_lt, t_le_U j, U_ge j]

theorem x_le_two_pow (j : ℕ) : x j ≤ 2^j := by
  induction j with
  | zero => simp [x_zero]
  | succ j ih =>
    rw [pow_succ]
    linarith only [x_upper j, x_pos j, ih]

theorem mT_ge (j : ℕ) : (row6.W j : ℝ) * 2^100 ≤ 2^row6.mT j := by
  change _ ≤ (2 : ℝ)^(150 + j)
  rw [pow_add]
  linarith only [W_le_x j, x_le_two_pow j, x_pos j]

theorem dT_ge (j : ℕ) (hj : 216 ≤ j) :
    (row6.lmax j * (1 / mu - 1) + row6.zeta j) / L3 ≤ row6.dT j := by
  rw [div_le_iff₀ (by linarith only [L3_gt] : 0 < L3), mul_sub, mul_one, mul_one_div, zeta_eq]
  have h := mul_le_mul_of_nonneg_left L3_gt.le (Nat.cast_nonneg (α := ℝ) (row6.dT j))
  have hl := lam_upper j
  rw [lmax_eq] at hl ⊢
  linarith only [h, hl, (dT_bounds j).1, s_pos j, U_late j hj]

theorem tpack (j : ℕ) :
    3^(row6.k j + row6.dT j + row6.dmaxF j) * 2^40 ≤ 2^row6.S j := by
  apply pow_pack
  push_cast
  rw [s_eq]
  linarith only [k_upper j, (dT_bounds j).2, dmax_small j, s_ge j]

theorem toff (j : ℕ) (hj : 216 ≤ j) (N : ℕ) (hN : (N : ℝ) ≤ row6.lmax j / mu + row6.zeta j) :
    3^N * 3^row6.dmaxF j * 2^10 ≤ 2^N * 2^row6.S j := by
  rw [← pow_add, ← pow_add]
  apply pow_pack
  push_cast
  rw [s_eq]
  rw [zeta_eq] at hN
  linarith only [hN, lam_upper j, U_late j hj, dmax_small j, s_ge j]

theorem dmin_succ (j : ℕ) :
    (row6.dminF (j+1) : ℝ) = (row6.dminF j : ℝ) + row6.dminB (j+1) := by
  simp only [Sched.dminF, sum_range_succ, Nat.cast_add]

theorem overlap (j : ℕ) (hj : 216 ≤ j) : row6.aR (j+1) ≤ row6.bR j := by
  have hw : row6.dmaxF j ≤ row6.dminF j + 2 * radSum row6.r j :=
    dmaxOf_le_dminOf_add _ _ _
  have hw' : (row6.dmaxF j : ℝ) ≤ (row6.dminF j : ℝ) + 2 * radSum row6.r j := by
    exact_mod_cast hw
  have hb : row6.B (j+1) ≤ 2 * row6.dminB (j+1) + 2 * row6.r (j+1) := by
    unfold Sched.dminB winLo
    omega
  have hb' : (row6.B (j+1) : ℝ) ≤ 2 * (row6.dminB (j+1) : ℝ) + 2 * row6.r (j+1) := by
    exact_mod_cast hb
  have h1 := mul_le_mul_of_nonneg_right hw' (by linarith only [L3_gt] : 0 ≤ L3)
  have h2 := mul_le_mul_of_nonneg_left L3_lt.le (Nat.cast_nonneg (α := ℝ) (radSum row6.r j))
  have h3 := mul_le_mul_of_nonneg_left L3_gt.le (Nat.cast_nonneg (α := ℝ) (row6.dminB (j+1)))
  rw [Sched.aR, Sched.bR, s_eq, s_eq, s_succ, dmin_succ, lmax_eq]
  linarith only [h1, h2, h3, hb', R_le j, r_upper j, U_late j hj,
    (B_bounds j).2, s_ge j]

theorem grow (j : ℕ) : row6.aR j + 1 ≤ row6.aR (j+1) := by
  have hb : 2 * row6.dminB (j+1) ≤ row6.B (j+1) + 1 := by
    unfold Sched.dminB winLo
    omega
  have hb' : 2 * (row6.dminB (j+1) : ℝ) ≤ (row6.B (j+1) : ℝ) + 1 := by
    exact_mod_cast hb
  have h := mul_le_mul_of_nonneg_left L3_lt.le (Nat.cast_nonneg (α := ℝ) (row6.dminB (j+1)))
  rw [Sched.aR, Sched.aR, s_eq, s_eq, s_succ, dmin_succ]
  linarith only [h, hb', (B_bounds j).1, s_ge j]

end CollatzPosDens.Level.FixedTime.Row6

end
