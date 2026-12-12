module

public import Level.Five.EarlyPack
public import Level.Five.LateScheduleTail
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Probabilities of omitting either entry window -/

@[expose] public section

namespace CollatzLocal.Five.Early

open CollatzPosDens.Level.FixedTime

theorem exp_to_bits {u : ℝ} (k : ℕ) (h : u ≤ -((k : ℝ) + 1) * Real.log 2) :
    2 * Real.exp u ≤ 1 / 2 ^ k := by
  refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h)
    (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
  rw [neg_mul, Real.exp_neg, ← Nat.cast_succ, Real.exp_nat_mul,
    Real.exp_log (by norm_num : (0 : ℝ) < 2), pow_succ]
  exact le_of_eq (by field_simp)

noncomputable def err (j : ℕ) : ℝ := 1 / 2 ^ (32 + j / 4 : ℕ)

theorem err_anti : Antitone err := by
  intro i j h
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) (show 32 + i / 4 ≤ 32 + j / 4 by omega))

theorem numeric {j B r : ℕ} (hb : 1 ≤ B)
    (hr : 289 * B * (100 + j) ≤ 2500 * r ^ 2) :
    2 * Real.exp (-2 * (r : ℝ) ^ 2 / B) ≤ err j := by
  have hB : 0 < (B : ℝ) := by exact_mod_cast hb
  have he : 289 * (B : ℝ) * (100 + j) ≤ 2500 * (r : ℝ) ^ 2 := by exact_mod_cast hr
  have hl : 4 * ((j / 4 : ℕ) : ℝ) ≤ j := by exact_mod_cast (by omega : 4 * (j / 4) ≤ j)
  have hl' : ((32 + j / 4 : ℕ) + (1 : ℝ)) * Real.log 2 ≤
      0.7 * (33 + (j : ℝ) / 4) := by
    push_cast
    calc
      _ ≤ (32 + ((j / 4 : ℕ) : ℝ) + 1) * 0.7 :=
        mul_le_mul_of_nonneg_left (by linarith only [Real.log_two_lt_d9]) (by positivity)
      _ ≤ _ := by linarith only [hl]
  apply exp_to_bits
  rw [div_le_iff₀ hB]
  linarith only [he, mul_le_mul_of_nonneg_right hl' hB.le,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) j) hB.le, hB]

theorem first_loss {j : ℕ} (hj : j < 95) :
    1 - bmass (row5.blk (j + 1)) ≤ err j := by
  obtain ⟨x, _, rfl, ha, hv, _⟩ := Entry.schedule j hj
  obtain ⟨_, _, hb, hr, _⟩ := ha
  have hS := hv.2.2.1
  have hw : x.Windows := hv.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨hB, _, hroot, _, hl, _⟩ := hw
  have hp := hroot.2.2
  rw [Entry.radNum, Entry.radDen, ite_eq_left hS, ite_eq_left hS, ← hB] at hp
  unfold Entry.Stage.l at hl
  unfold Sched.blk Sched.dminB Sched.dmaxB
  rw [row5_block, row5_radius hj.le, ← hb, ← hr]
  exact (one_sub_bmass_window_le (B := x.B) (r := x.r) (by omega) (by omega)).trans
    (numeric (by omega) hp)

theorem reset_loss : 1 - bmass (row5.blk (95 + 1)) ≤ (1 : ℝ) / 2 ^ (52 : ℕ) := by
  have ht := LateSchedule.hoeffding 0
  rw [LateSchedule.p, LateSchedule.x_zero, one_pow, div_one] at ht
  exact ht.trans (exp_to_bits 52 (by push_cast; linarith only [Real.log_two_lt_d9]))

theorem second_loss {j : ℕ} (hj : j < 95) :
    1 - bmass (row5.blk (j + 2)) ≤ err j + (1 : ℝ) / 2 ^ (52 : ℕ) := by
  rcases lt_or_eq_of_le (show j + 1 ≤ 95 by omega) with h | h
  · exact (first_loss h).trans ((err_anti (Nat.le_succ _)).trans
      (le_add_of_nonneg_right (by positivity)))
  · rw [show j + 2 = 95 + 1 by omega]
    exact reset_loss.trans (le_add_of_nonneg_left (by unfold err; positivity))

end CollatzLocal.Five.Early
end
