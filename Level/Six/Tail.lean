module

public import Level.Dyadic.Core
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Length and one-sided loss in the sign estimate

The centered frequency gives a bound on the entire first block,
including the extra bit. Its upper tail above five sixths of the
conductor costs at most two hundredths on the cubic scale.
-/

@[expose] public section

namespace CollatzLocal.Binary
open Finset CollatzPosDens.Level.FixedTime

theorem sign_length {s u : ℕ} {a : ℤ} (ha : Odd a)
    (hb : 2 ^ (u + 1) * |a| ≤ (3 : ℤ) ^ s) : 63 * (u + 1) ≤ 100 * s := by
  have ha₀ : a ≠ 0 := by rintro rfl; simp at ha
  have ha₁ : 1 ≤ |a| := by have := abs_pos.mpr ha₀; omega
  have hl : (2 : ℤ) ^ (u + 1) ≤ 3 ^ s :=
    (le_mul_of_one_le_right (by positivity) ha₁).trans hb
  apply (pow_le_pow_iff_right₀ (by norm_num : (1 : ℤ) < 2)).mp
  rw [Nat.mul_comm 63, pow_mul]
  apply (pow_le_pow_left₀ (by positivity) hl 63).trans
  rw [← pow_mul, Nat.mul_comm s 63, pow_mul, pow_mul]
  exact pow_le_pow_left₀ (by positivity) (by norm_num) _

private theorem sign_exp {x y : ℝ} (hx : 1 ≤ x) (hy : 4 * x ≤ y) :
    Real.exp (-y) * x ^ 3 ≤ 0.02 := by
  have hx₀ : 0 ≤ x := zero_le_one.trans hx
  have he : 50 ≤ Real.exp 4 := by
    calc
      (50 : ℝ) ≤ 2.7 ^ 4 := by norm_num
      _ ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num)
        (by linarith only [Real.exp_one_gt_d9]) _
      _ = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
  have h₁ : x ≤ Real.exp (x - 1) := by linarith only [Real.add_one_le_exp (x - 1)]
  have h : 50 * x ^ 3 ≤ Real.exp y := by
    calc
      _ ≤ Real.exp 4 * Real.exp (x - 1) ^ 3 :=
        mul_le_mul he (pow_le_pow_left₀ hx₀ h₁ 3) (by positivity) (Real.exp_pos _).le
      _ = Real.exp (4 + 3 * (x - 1)) := by rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
      _ ≤ Real.exp y := Real.exp_le_exp.mpr (by linarith only [hx, hy])
  rw [Real.exp_neg, inv_mul_eq_div, div_le_iff₀ (Real.exp_pos _)]
  linarith only [h]

theorem sign_tail {s n : ℕ} (hs : 2048 < s) (hn : 1 ≤ n) (hns : 63 * n ≤ 100 * s) :
    (#{w ∈ allWords n | 5 * s < 6 * ones w} : ℝ) * ((s : ℝ) / 2048) ^ 3 ≤
      0.02 * 2 ^ n := by
  let r : ℝ := 5 * s / 126
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast hn
  have hs' : (2048 : ℝ) < s := by exact_mod_cast hs
  have hns' : (63 : ℝ) * n ≤ 100 * s := by exact_mod_cast hns
  have hr : 0 ≤ r := by unfold r; positivity
  have hsub : #{w ∈ allWords n | 5 * s < 6 * ones w} ≤
      #{w ∈ allWords n | (n : ℝ) / 2 + r < ones w} := by
    apply card_le_card
    intro w hw
    obtain ⟨hm, hd⟩ := mem_filter.mp hw
    have hd' : (5 : ℝ) * s < 6 * ones w := by exact_mod_cast hd
    refine mem_filter.mpr ⟨hm, ?_⟩
    unfold r
    linarith only [hd', hns']
  have he : (s : ℝ) / 504 ≤ 2 * r ^ 2 / n := by
    rw [le_div_iff₀ hn₀]
    unfold r
    linarith only [mul_le_mul_of_nonneg_left hns' (Nat.cast_nonneg (α := ℝ) s)]
  have hexp : Real.exp (-(2 * r ^ 2 / n)) * ((s : ℝ) / 2048) ^ 3 ≤ 0.02 :=
    sign_exp (by linarith only [hs']) (by linarith only [hs', he])
  have hb := (Nat.cast_le (α := ℝ) |>.mpr hsub).trans (card_ones_gt_le hn hr)
  calc
    _ ≤ (2 ^ n * Real.exp (-2 * r ^ 2 / n)) * ((s : ℝ) / 2048) ^ 3 :=
      mul_le_mul_of_nonneg_right hb (by positivity)
    _ = (2 : ℝ) ^ n * (Real.exp (-(2 * r ^ 2 / n)) * ((s : ℝ) / 2048) ^ 3) := by
      rw [_root_.mul_assoc, neg_mul, neg_div]
    _ ≤ (2 : ℝ) ^ n * 0.02 := mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = _ := mul_comm _ _

end CollatzLocal.Binary
end
