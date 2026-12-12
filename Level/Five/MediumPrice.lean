module

public import Level.Five.MediumUpper
import Level.Five.SwapPriceScale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform prices for skips from 165 through 550

Two binomial atoms and one lower-tail exponential suffice per skip.
The integer certificate covers both choices at each common endpoint.
-/

@[expose] public section
namespace CollatzLocal.Five.Medium

private theorem point_cast {n j : ℕ} (hj : j ≤ n) :
    (point n j : ℝ) = 80 ^ n * atom n Swap.t j := by
  rw [point_eq hj, Swap.weight_cast hj, atom]

private theorem main_cast {k : ℕ} (hm : pivot k ≤ k) (u A E : ℕ) :
    c u * ((81 / 80) ^ k * ((A : ℝ) / 10000) +
      atom k Swap.t (pivot k) * (2 * E * 3 ^ pivot k / 2 ^ k + 8 / 3)) =
        (mainN u k A E : ℝ) / mainD u k := by
  rw [mainN, mainD, c, show b / Swap.t = 6320 / 6437 by norm_num [b, Swap.t], div_pow, div_pow]
  push_cast
  rw [point_cast hm]
  field_simp
  ring

private theorem high_cast {u n : ℕ} (hh : start u ≤ n) :
    364 / 41 * atom n Swap.t (start u) = (highN u n : ℝ) / highD n := by
  rw [highN, highD]
  push_cast
  rw [point_cast hh]
  field_simp

private theorem low_cast (u k : ℕ) :
    (2 * b) ^ d u * (3 / 4 : ℝ) ^ k = (lowN u k : ℝ) / lowD u k := by
  rw [lowN, lowD, show 2 * b = 316 / 157 by norm_num [b], div_pow, div_pow]
  push_cast
  ring

private theorem add_fractions {a b c x y z : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (h : 1000 * (a * y * z + x * b * z + x * y * c) ≤ 995 * (x * y * z)) :
    (a : ℝ) / x + (b : ℝ) / y + (c : ℝ) / z ≤ 995 / 1000 := by
  have hx' : (0 : ℝ) < x := Nat.cast_pos.mpr hx
  have hy' : (0 : ℝ) < y := Nat.cast_pos.mpr hy
  have hz' : (0 : ℝ) < z := Nat.cast_pos.mpr hz
  have hr := (Nat.cast_le (α := ℝ)).mpr h
  push_cast at hr
  field_simp
  linarith only [hr]

theorem cost_valid {u k M A E s : ℕ} (hv : Valid u k (k + M) A E)
    (h4 : 4 ≤ s) (hs : s₀ u ≤ s) {P : ℝ} (hP : P ≤ 13 / 5 * Swap.t ^ (s - 4)) :
    cost u k M s P ((A : ℝ) / 10000) E ≤ 995 / 1000 := by
  obtain ⟨hm, hh, hl, hr, ht, he⟩ := hv
  unfold cost
  refine (add_le_add (add_le_add
    (main_le hm hl hr u (by positivity : (0 : ℝ) ≤ (A : ℝ) / 10000) (Nat.cast_nonneg E))
    (high_le h4 hs ht hP)) (low_le u k)).trans ?_
  rw [main_cast hm, high_cast hh, low_cast]
  exact add_fractions (by unfold mainD; positivity) (by unfold highD; positivity)
    (by unfold lowD; positivity) he

theorem cost63 {u s : ℕ} (hl : 165 ≤ u) (hu : u ≤ 240) (hs : s₀ u ≤ s)
    {P : ℝ} (hP : P ≤ 13 / 5 * Swap.t ^ (s - 4)) :
    cost u (u - 55) 63 s P 0.0645 134 < 1 := by
  have h4 : 4 ≤ s := by unfold s₀ at hs; omega
  have h := cost_valid (valid63 hl hu) h4 hs hP
  rw [Nat.cast_ofNat, Nat.cast_ofNat, show (645 : ℝ) / 10000 = 0.0645 by norm_num] at h
  exact h.trans_lt (by norm_num)

theorem cost126 {u s : ℕ} (hl : 240 ≤ u) (hu : u ≤ 290) (hs : s₀ u ≤ s)
    {P : ℝ} (hP : P ≤ 13 / 5 * Swap.t ^ (s - 4)) :
    cost u (u - 117) 126 s P 0.0724 723 < 1 := by
  have h4 : 4 ≤ s := by unfold s₀ at hs; omega
  have h := cost_valid (valid126 hl hu) h4 hs hP
  rw [Nat.cast_ofNat, Nat.cast_ofNat, show (724 : ℝ) / 10000 = 0.0724 by norm_num] at h
  exact h.trans_lt (by norm_num)

theorem cost158 {u s : ℕ} (hl : 290 ≤ u) (hu : u ≤ 550) (hs : s₀ u ≤ s)
    {P : ℝ} (hP : P ≤ 13 / 5 * Swap.t ^ (s - 4)) :
    cost u (u - 148) 158 s P 0.0894 1509 < 1 := by
  have h4 : 4 ≤ s := by unfold s₀ at hs; omega
  have h := cost_valid (valid158 hl hu) h4 hs hP
  rw [Nat.cast_ofNat, Nat.cast_ofNat, show (894 : ℝ) / 10000 = 0.0894 by norm_num] at h
  exact h.trans_lt (by norm_num)

end CollatzLocal.Five.Medium
end
