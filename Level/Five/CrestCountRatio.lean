module

public import Level.Five.CrestCountCentral
public import Level.Five.TiltMass
import Mathlib.Tactic.Positivity

/-!
# Geometric sum of signed count norms

Moving one exponent from the positive to the negative factor multiplies
the central coefficient by a rational function of the two exponents.
After including the binomial multiplicity, the largest successive ratio
is bounded by the first one. The bound also covers the single term at
`r = 0`.
-/

@[expose] public section
namespace CollatzLocal.Five.CrestCount
open Finset Tilt

/-- The square root of the unweighted contribution of index `i`. -/
noncomputable def v (M r i : ℕ) : ℝ :=
  Real.sqrt ((r.choose i : ℝ) / 8 * (4 * mass (i + 1) (M - (i + 1))))

/-- Geometric majorant for successive terms. -/
noncomputable def ratio (M r : ℕ) : ℝ :=
  Real.sqrt (3 * (r : ℝ) / (2 * M - 3))

/-- The factor in the weighted count inequality, with suffix length `h`. -/
noncomputable def L (M h : ℕ) : ℝ :=
  (0.381 / Real.sqrt (Real.sqrt ((M : ℝ) ^ 3))) / (1 - ratio M (h - 1))

theorem v_sq (M r i : ℕ) :
    v M r i ^ 2 = (r.choose i : ℝ) * mass (i + 1) (M - (i + 1)) / 2 := by
  have hm := mass_nonneg (i + 1) (M - (i + 1))
  rw [v, Real.sq_sqrt (by positivity)]
  ring

theorem v_zero {M : ℕ} (hM : 1 ≤ M) (r : ℕ) :
    v M r 0 = Real.sqrt (u (M - 1) / (4 * M)) := by
  have hc : 2 * (M : ℝ) * mass 1 (M - 1) = u (M - 1) := by
    have he := mass_succ_left 0 (M - 1)
    rw [mass_zero_left, Nat.cast_zero, zero_add, Nat.cast_sub hM, Nat.cast_one,
      sub_add_cancel, mul_zero, zero_add (1 : ℝ), one_mul] at he
    exact he
  rw [v, Nat.choose_zero_right, Nat.cast_one]
  congr 1
  rw [eq_div_iff (by positivity)]
  linarith only [hc]

private theorem mass_transfer (a b : ℕ) :
    (2 * (b : ℝ) + 1) * mass (a + 1) b = (2 * (a : ℝ) + 1) * mass a (b + 1) := by
  apply mul_left_cancel₀ (by positivity : 2 * ((a : ℝ) + b + 1) ≠ 0)
  rw [mul_left_comm, mass_succ_left, mul_left_comm (2 * ((a : ℝ) + b + 1)),
    mass_succ_right, mul_left_comm]

private theorem v_step_sq {M r i : ℕ} (hi : i < r) (hr : r < M) :
    ((i : ℝ) + 1) * (2 * M - 3 - 2 * i) * v M r (i + 1) ^ 2 =
      ((r : ℝ) - i) * (2 * i + 3) * v M r i ^ 2 := by
  have hc : (2 * (M : ℝ) - 3 - 2 * i) * mass (i + 1 + 1) (M - (i + 1 + 1)) =
      (2 * (i : ℝ) + 3) * mass (i + 1) (M - (i + 1)) := by
    have he := mass_transfer (i + 1) (M - (i + 1 + 1))
    rw [show M - (i + 1 + 1) + 1 = M - (i + 1) by omega,
      Nat.cast_sub (by omega : i + 1 + 1 ≤ M)] at he
    push_cast at he
    linarith only [he]
  have hb : (r.choose (i + 1) : ℝ) * ((i : ℝ) + 1) = (r.choose i : ℝ) * ((r : ℝ) - i) := by
    rw [← Nat.cast_sub hi.le]
    exact_mod_cast Nat.choose_succ_right_eq r i
  rw [v_sq, v_sq]
  calc
    _ = (r.choose (i + 1) : ℝ) * ((i : ℝ) + 1) *
        ((2 * (M : ℝ) - 3 - 2 * i) * mass (i + 1 + 1) (M - (i + 1 + 1))) / 2 := by ring
    _ = _ := by rw [hb, hc]; ring

/-- Exact recurrence of the squared terms before geometric comparison. -/
theorem v_ratio_sq {M r i : ℕ} (hi : i < r) (hr : r < M) :
    v M r (i + 1) ^ 2 =
      (((r : ℝ) - i) / (i + 1) * ((2 * i + 3) / (2 * M - 3 - 2 * i))) * v M r i ^ 2 := by
  have h : (i : ℝ) + 2 ≤ M := by exact_mod_cast (show i + 2 ≤ M by omega)
  have hd : 0 < 2 * (M : ℝ) - 3 - 2 * i := by linarith only [h]
  rw [div_mul_div_comm, div_mul_eq_mul_div, eq_div_iff (by positivity), mul_comm]
  exact v_step_sq hi hr

private theorem step_bound {i r d : ℝ} (hi : 0 ≤ i) (hir : i ≤ r) (hr : 3 * r < d) :
    (r - i) / (i + 1) * ((2 * i + 3) / (d - 2 * i)) ≤ 3 * r / d := by
  have hd : 0 < d := by linarith only [hi, hir, hr]
  have he : 0 < d - 2 * i := by linarith only [hi, hir, hr]
  have ha : (2 * i + 3) / (i + 1) ≤ 3 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [hi]
  have hb : (r - i) / (d - 2 * i) ≤ r / d := by
    rw [div_le_div_iff₀ he hd]
    linarith only [mul_nonneg hi (by linarith only [hi, hir, hr] : 0 ≤ d - 2 * r)]
  calc
    _ = (2 * i + 3) / (i + 1) * ((r - i) / (d - 2 * i)) := by
      rw [div_mul_div_comm, div_mul_div_comm, mul_comm (r - i)]
    _ ≤ 3 * (r / d) :=
      mul_le_mul ha hb (div_nonneg (sub_nonneg.mpr hir) he.le) (by norm_num)
    _ = _ := (mul_div_assoc ..).symm

private theorem gap {M r : ℕ} (hr : 3 * r < 2 * M - 3) :
    3 * (r : ℝ) < 2 * M - 3 := by
  rw [lt_sub_iff_add_lt]
  exact_mod_cast (show 3 * r + 3 < 2 * M by omega)

theorem ratio_lt_one {M r : ℕ} (hr : 3 * r < 2 * M - 3) : ratio M r < 1 := by
  have hd := lt_of_le_of_lt (by positivity : 0 ≤ 3 * (r : ℝ)) (gap hr)
  rw [ratio, ← Real.sqrt_one]
  exact Real.sqrt_lt_sqrt (by positivity) ((div_lt_one hd).mpr (gap hr))

theorem L_pos {M h : ℕ} (hr : 3 * (h - 1) < 2 * M - 3) : 0 < L M h := by
  have hm : 0 < M := by omega
  exact div_pos (by positivity) (sub_pos.mpr (ratio_lt_one hr))

theorem v_step_le {M r i : ℕ} (hi : i < r) (hr : 3 * r < 2 * M - 3) :
    v M r (i + 1) ≤ ratio M r * v M r i := by
  have hd := lt_of_le_of_lt (by positivity : 0 ≤ 3 * (r : ℝ)) (gap hr)
  apply le_of_sq_le_sq _ (show 0 ≤ ratio M r * v M r i from
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  rw [v_ratio_sq hi (by omega), mul_pow (ratio M r), ratio, Real.sq_sqrt (by positivity)]
  exact mul_le_mul_of_nonneg_right
    (step_bound (Nat.cast_nonneg i) (Nat.cast_le.mpr hi.le) (gap hr)) (sq_nonneg _)

/-- Summing the one-step comparison bounds the geometric tail, including index zero. -/
theorem sum_v_le {M r : ℕ} (hM : 63 ≤ M) (hr : 3 * r < 2 * M - 3) :
    ∑ i ∈ range (r + 1), v M r i ≤ L M (r + 1) := by
  have h0 : v M r 0 ≤ 0.381 / Real.sqrt (Real.sqrt ((M : ℝ) ^ 3)) := by
    rw [v_zero (by omega : 1 ≤ M)]
    exact first_le hM
  have hs : ∑ i ∈ range r, v M r (i + 1) ≤ ratio M r * ∑ i ∈ range r, v M r i := by
    rw [mul_sum]
    exact sum_le_sum fun i hi => v_step_le (mem_range.mp hi) hr
  have hp : ∑ i ∈ range r, v M r i ≤ ∑ i ∈ range (r + 1), v M r i := by
    rw [sum_range_succ]
    exact le_add_of_nonneg_right (Real.sqrt_nonneg _)
  have ht := hs.trans (mul_le_mul_of_nonneg_left hp (Real.sqrt_nonneg _))
  rw [L, Nat.add_sub_cancel, le_div_iff₀ (sub_pos.mpr (ratio_lt_one hr))]
  linarith only [h0, ht, sum_range_succ' (v M r) r]

end CollatzLocal.Five.CrestCount
end
