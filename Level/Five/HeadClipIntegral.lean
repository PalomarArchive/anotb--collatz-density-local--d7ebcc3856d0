module

public import Level.Five.EntryPriceDefs
public import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The sum of fifth powers over a head window

A lower bound on the first difference of the inverse fourth power
pays for each retained count. Summing the differences leaves the two
endpoints used in the entry comparison.
-/

@[expose] public section

namespace CollatzLocal.Five

open Finset

private theorem fifth_step {x : ℝ} (hx : 0 < x) :
    (1000 / (x + 1)) ^ 5 ≤ 1000 ^ 5 / 4 * (1 / x ^ 4 - 1 / (x + 1) ^ 4) := by
  have he : 1 / x ^ 4 - 1 / (x + 1) ^ 4 - 4 / (x + 1) ^ 5 =
      (10 * x ^ 3 + 10 * x ^ 2 + 5 * x + 1) / (x ^ 4 * (x + 1) ^ 5) := by
    field_simp
    ring
  have h : 4 / (x + 1) ^ 5 ≤ 1 / x ^ 4 - 1 / (x + 1) ^ 4 := by
    rw [← sub_nonneg, he]
    positivity
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h
    (by positivity : (0 : ℝ) ≤ 1000 ^ 5 / 4))
  rw [div_pow]
  ring

/-- A telescoping majorant for any nonempty window below the band origin. -/
theorem head_integral_sum {lo hi m : ℕ} (hl : lo ≤ hi) (hh : hi < m) :
    (∑ d ∈ Icc lo hi, (1000 / ((m + 1 - d : ℕ) : ℝ)) ^ 5) ≤
      1000 ^ 5 / 4 * (1 / ((m - hi : ℕ) : ℝ) ^ 4 - 1 / ((m + 1 - lo : ℕ) : ℝ) ^ 4) := by
  let g (d : ℕ) : ℝ := 1 / ((m + 1 - d : ℕ) : ℝ) ^ 4
  calc
    _ ≤ ∑ d ∈ Icc lo hi, 1000 ^ 5 / 4 * (g (d + 1) - g d) := by
      apply sum_le_sum
      intro d hd
      have hd' := (mem_Icc.mp hd).2
      dsimp only [g]
      rw [Nat.add_sub_add_right, show m + 1 - d = m - d + 1 by omega, Nat.cast_succ]
      exact fifth_step (Nat.cast_pos.mpr (by omega))
    _ = _ := by
      rw [← mul_sum, sum_Icc_sub hl g]
      dsimp only [g]
      rw [Nat.add_sub_add_right]

namespace Entry

variable {x : Stage} {b : Band}

theorem Band.Valid.integral_sum (h : b.Valid x) :
    (∑ d ∈ Icc b.dmin b.dmax, (1000 / ((b.m + 1 - d : ℕ) : ℝ)) ^ 5) ≤ b.integral := by
  obtain ⟨_, _, _, _, _, _, _, hl, _, hh, _⟩ := h
  exact head_integral_sum (m := b.m) hl (by omega)

/-- The same majorant covers every higher conductor within the band. -/
theorem Band.Valid.integral_at (h : b.Valid x) {a : ℕ} (ha : b.m < a) :
    (∑ d ∈ Icc b.dmin b.dmax, (1000 / ((a - d : ℕ) : ℝ)) ^ 5) ≤ b.integral := by
  refine le_trans (sum_le_sum ?_) h.integral_sum
  intro d hd
  have hd' := (mem_Icc.mp hd).2
  obtain ⟨_, _, _, _, _, _, _, _, _, hh, _⟩ := h
  apply pow_le_pow_left₀ (by positivity)
  exact div_le_div_of_nonneg_left (by norm_num) (Nat.cast_pos.mpr (by omega))
    (Nat.cast_le.mpr (by omega))

theorem Band.Valid.head_pos (h : b.Valid x) : 0 < b.H := by
  obtain ⟨hm, _, _, he, _⟩ := h
  omega

theorem Band.Valid.head_size (h : b.Valid x) : 3 ^ b.n ≤ 2 ^ b.H := by
  obtain ⟨_, _, _, he, _⟩ := h
  apply (Nat.pow_le_pow_iff_left (by decide : (200 : ℕ) ≠ 0)).mp
  rw [← pow_mul, ← pow_mul, Nat.mul_comm b.n 200, pow_mul]
  calc
    (3 ^ 200) ^ b.n ≤ (2 ^ 317) ^ b.n := Nat.pow_le_pow_left (by decide +kernel) _
    _ ≤ 2 ^ (b.H * 200) := by rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) (by omega)

end Entry

end CollatzLocal.Five
end
