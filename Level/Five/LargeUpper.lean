module

public import Level.Five.LargeUpperFrac
import Level.Five.MediumUpperRow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounds throughout a large-skip interval

The square root in the denominator decreases as M grows. The remaining
increasing powers use the largest M or word length. For the omitted
upper tail a direct tilt by 3/2 suffices.
-/

@[expose] public section
namespace CollatzLocal.Five.Large
open CrestCount Finset

private theorem factor_val (x : Cell) (hr : x.R < 100000) :
    x.factor.val = 0.381 / ((x.G : ℝ) / 1000) / (1 - (x.R : ℝ) / 100000) := by
  rw [Cell.factor, Fraction.val]
  push_cast [Nat.cast_sub hr.le]
  rw [show (1 - (x.R : ℝ) / 100000) = (100000 - x.R) / 100000 by ring]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

theorem Cell.Roots.le {x : Cell} {m M : ℕ} (h : x.Roots m) (hm : m ≤ M) :
    0 ≤ L M 15 ∧ L M 15 ≤ x.factor.val := by
  obtain ⟨hm₀, hr, hg, hR, hG⟩ := h
  have hR' : 42 * 100000 ^ 2 ≤ x.R ^ 2 * (2 * M - 3) :=
    hR.trans (Nat.mul_le_mul_left _ (by omega))
  have hG' : x.G ^ 4 ≤ M ^ 3 * 1000 ^ 4 :=
    hG.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hm _))
  have h₁ : ratio M 14 ≤ (x.R : ℝ) / 100000 := by
    have hd : (0 : ℝ) < 2 * M - 3 := sub_pos.mpr (by exact_mod_cast show 3 < 2 * M by omega)
    rw [ratio, Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [div_pow, div_le_div_iff₀ hd (by positivity)]
    have hc := (Nat.cast_le (α := ℝ)).mpr hR'
    push_cast [Nat.cast_sub (by omega : 3 ≤ 2 * M)] at hc
    norm_num at hc ⊢
    exact hc
  have h₂ : (x.G : ℝ) / 1000 ≤ Real.sqrt (Real.sqrt ((M : ℝ) ^ 3)) := by
    apply Real.le_sqrt_of_sq_le
    apply Real.le_sqrt_of_sq_le
    rw [← pow_mul, div_pow, div_le_iff₀ (by positivity)]
    exact_mod_cast hG'
  have hh : (x.R : ℝ) / 100000 < 1 :=
    (div_lt_one (by norm_num : (0 : ℝ) < 100000)).mpr (by exact_mod_cast hr)
  refine ⟨(L_pos (by omega : 3 * (15 - 1) < 2 * M - 3)).le, ?_⟩
  rw [L, show 15 - 1 = 14 by decide, factor_val x hr]
  exact (div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_left (by norm_num) (by positivity) h₂)
    (sub_nonneg.mpr (h₁.trans hh.le))).trans
      (div_le_div_of_nonneg_left (by positivity) (sub_pos.mpr hh) (sub_le_sub_left h₁ 1))

/-- One count contribution and its phase error, for any of the three slopes. -/
theorem PricePass.le {k n q H E : ℕ} {l a : Fraction} (h : PricePass k n q l a H E)
    (hq : 0 < q) {z : ℝ} (he : slope q = z) (hz : 1 ≤ z)
    {M : ℕ} (hn : k + M ≤ n) {D w : ℝ} (hd : 0 ≤ D) (hd' : D ≤ l.val)
    (hw : w ^ 2 ≤ a.val) :
    D ^ 2 * (w ^ 2 * S z ^ k * Tilt.J z ^ M) ≤ ((H : ℝ) / 10000) ^ 2 ∧
    30 * 0.9692 ^ k * w * Kraw.Z z ^ (k + M) ≤ (E : ℝ) / 10000 := by
  have hJ : 1 ≤ Tilt.J z := by
    have h' := mul_le_mul_of_nonneg_right hz (zero_le_one.trans hz)
    unfold Tilt.J
    nlinarith only [h']
  have hZ : 1 ≤ Kraw.Z z := by unfold Kraw.Z; linarith only [hz]
  have hZ₀ := zero_le_one.trans hZ
  have hS : 0 ≤ S z ^ k := by unfold S; positivity
  have hJ₀ := zero_le_one.trans hJ
  have ha := (sq_nonneg w).trans hw
  have hc := h.1.le
  have hu := h.2.le
  rw [countSq_val k _ hq, he] at hc
  rw [errorSq_val k _ hq, he] at hu
  constructor
  · refine le_trans ?_ hc
    exact mul_le_mul (pow_le_pow_left₀ hd hd' _)
      (mul_le_mul (mul_le_mul_of_nonneg_right hw hS)
        (pow_le_pow_right₀ hJ (by omega)) (pow_nonneg hJ₀ _) (mul_nonneg ha hS))
      (by positivity) (sq_nonneg _)
  · have hv : 30 * 0.9692 ^ k * Kraw.Z z ^ (k + M) ≤ 30 * 0.9692 ^ k * Kraw.Z z ^ n :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hZ hn) (by positivity)
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_right_comm (30 * 0.9692 ^ k) w, mul_pow]
    exact (mul_le_mul (pow_le_pow_left₀ (by positivity) hv _) hw
      (sq_nonneg w) (sq_nonneg _)).trans hu

private theorem high_point {y s x : ℕ} (hy : y ≤ s) (hx : s ≤ x + 3) {P : ℝ}
    (hP : P ≤ 13 / 5 * Swap.t ^ (s - 4)) :
    P ≤ 9 * (41 / 60) ^ y * (3 / 2) ^ x := by
  calc
    _ ≤ 13 / 5 * Swap.t ^ s := hP.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ Weight.t_gt_one.le (Nat.sub_le _ _))
        (by norm_num))
    _ = 13 / 5 * ((41 / 60) ^ s * (3 / 2) ^ s) := by
      rw [← mul_pow, show Swap.t = 41 / 60 * (3 / 2) by norm_num [Swap.t]]
    _ ≤ 13 / 5 * ((41 / 60) ^ y * (3 / 2) ^ (x + 3)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul (pow_le_pow_of_le_one (by norm_num) (by norm_num) hy)
          (pow_le_pow_right₀ (by norm_num) hx) (by positivity) (by positivity)) (by norm_num)
    _ = (13 / 5 * (3 / 2) ^ 3) * ((41 / 60) ^ y * (3 / 2) ^ x) := by rw [pow_add]; ring
    _ ≤ _ := by
      rw [mul_assoc (9 : ℝ)]
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

/-- The endpoint charge for all counts x with s ≤ x + 3. -/
theorem high_tail {y s n N : ℕ} (hy : y ≤ s) (hn : n ≤ N)
    {P : ℝ} (hP : P ≤ 13 / 5 * Swap.t ^ (s - 4)) :
    P * Medium.high n s ≤ (tail y N).val := by
  calc
    _ ≤ 9 * (41 / 60) ^ y * ∑ x ∈ range (n + 1), Medium.atom n (3 / 2) x := by
      rw [Medium.high, mul_sum, mul_sum]
      refine sum_le_sum fun x _ => ?_
      rw [Medium.atom, mul_left_comm (9 * (41 / 60 : ℝ) ^ y)]
      have hx₀ : 0 ≤ Swap.p n x := by unfold Swap.p; positivity
      by_cases hx : s ≤ x + 3
      · rw [ite_eq_left hx, mul_one, mul_comm P]
        exact mul_le_mul_of_nonneg_left (high_point hy hx hP) hx₀
      rw [ite_eq_right hx, mul_zero, mul_zero]
      positivity
    _ ≤ _ := by
      rw [Medium.atom_sum, tail_val, show (1 + 3 / 2) / 2 = (5 / 4 : ℝ) by norm_num]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hn) (by positivity)

end CollatzLocal.Five.Large
end
