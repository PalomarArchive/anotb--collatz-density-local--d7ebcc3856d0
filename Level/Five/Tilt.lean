module

public import Level.Five.TiltBound
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exponentially weighted signed counts

Multiplication by the coefficient reversal turns the tilted square
sum into the middle coefficient of a product. Pairing each linear
factor with its reflection produces the perturbation (z - 1)²/(4z).
-/

@[expose] public section
namespace CollatzLocal.Five.Tilt

open Polynomial Finset

private theorem middle_squares (p : ℝ[X]) (M : ℕ) :
    (p * reflect M p).coeff M = ∑ l ∈ range (M + 1), p.coeff l ^ 2 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [coeff_reflect, revAt_le (Nat.sub_le M l), Nat.sub_sub_self (mem_range_succ_iff.mp hl), sq]

private theorem linear_power_degree {p : ℝ[X]} (hp : p.natDegree ≤ 1) (n : ℕ) :
    (p ^ n).natDegree ≤ n :=
  (natDegree_pow_le_of_le n hp).trans_eq (Nat.mul_one n)

private theorem reflect_linear_power {p : ℝ[X]} (hp : p.natDegree ≤ 1) (n : ℕ) :
    reflect n (p ^ n) = (reflect 1 p) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, reflect_mul _ _ (linear_power_degree hp n) hp, ih, pow_succ]

private theorem pair_product (a b : ℕ) {z : ℝ} (hz : z ≠ 0) :
    let p : ℝ[X] := (1 - C z * X) ^ a * (1 + C z * X) ^ b
    let t := (z - 1) ^ 2 / (4 * z)
    p * reflect (a + b) p =
      C ((4 * z) ^ (a + b)) * ((U + C t * X) ^ a * (V + C t * X) ^ b) := by
  let t := (z - 1) ^ 2 / (4 * z)
  have hc : C (4 * z) * C t = (C z - 1) ^ 2 := by
    unfold t
    rw [← map_mul, mul_div_cancel₀ _ (mul_ne_zero (by norm_num) hz), map_pow, map_sub, map_one]
  have hq : C (4 * z) * C ((4 : ℝ)⁻¹) = C z := by
    rw [← map_mul, show 4 * z * (4 : ℝ)⁻¹ = z by ring]
  have hu : (1 - C z * X) * (X - C z) = C (4 * z) * (U + C t * X) := by
    rw [U, mul_add (C (4 * z)), mul_neg, ← mul_assoc (C (4 * z)), hq,
      ← mul_assoc (C (4 * z)), hc]
    ring
  have hv : (1 + C z * X) * (X + C z) = C (4 * z) * (V + C t * X) := by
    rw [V, mul_add (C (4 * z)), ← mul_assoc (C (4 * z)), hq,
      ← mul_assoc (C (4 * z)), hc]
    ring
  have hx : (C z * X).natDegree ≤ 1 := natDegree_mul_le.trans (by simp)
  have ha : (1 - C z * X).natDegree ≤ 1 := (natDegree_sub_le _ _).trans (max_le (by simp) hx)
  have hb : (1 + C z * X).natDegree ≤ 1 := (natDegree_add_le _ _).trans (max_le (by simp) hx)
  dsimp only
  rw [reflect_mul _ _ (linear_power_degree ha a) (linear_power_degree hb b),
    reflect_linear_power ha, reflect_linear_power hb, reflect_sub, reflect_add, reflect_one,
    pow_one, reflect_C_mul, reflect_one_X, mul_one, mul_mul_mul_comm, ← mul_pow, ← mul_pow,
    hu, hv, mul_pow, mul_pow, mul_mul_mul_comm, ← pow_add, C_pow]

private theorem paired (a b : ℕ) {z : ℝ} (hz : z ≠ 0) :
    ∑ l ∈ range (a + b + 1), (((1 - X : ℝ[X]) ^ a * (1 + X) ^ b).coeff l) ^ 2 *
      z ^ (2 * l) = (4 * z) ^ (a + b) * center a b ((z - 1) ^ 2 / (4 * z)) := by
  let p : ℝ[X] := (1 - C z * X) ^ a * (1 + C z * X) ^ b
  have hp (l : ℕ) : p.coeff l = ((1 - X : ℝ[X]) ^ a * (1 + X) ^ b).coeff l * z ^ l := by
    rw [← comp_C_mul_X_coeff, mul_comp, pow_comp, pow_comp, sub_comp, add_comp, one_comp, X_comp]
  calc
    _ = (p * reflect (a + b) p).coeff (a + b) := by
      rw [middle_squares]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [hp, mul_pow, Nat.mul_comm 2 l, pow_mul]
    _ = _ := by
      dsimp only [p]
      rw [pair_product a b hz, coeff_C_mul, center]

/-- Exact tilted identity, before bounding the middle coefficient. -/
theorem sum_sq_tilt_eq {M k : ℕ} (hk : k ≤ M) {z : ℝ} (hz : z ≠ 0) :
    ∑ l ∈ range (M + 1), D M k l ^ 2 * z ^ (2 * l) =
      4 * z ^ M * center k (M - k) ((z - 1) ^ 2 / (4 * z)) := by
  have h := paired k (M - k) hz
  rw [Nat.add_sub_of_le hk] at h
  have hs : (2 * ((2 : ℝ) ^ M)⁻¹) ^ 2 * (4 : ℝ) ^ M = 4 := by
    rw [mul_pow, inv_pow, ← pow_mul, Nat.mul_comm M 2, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num,
      mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
  calc
    _ = (2 * ((2 : ℝ) ^ M)⁻¹) ^ 2 *
        ∑ l ∈ range (M + 1), (((1 - X : ℝ[X]) ^ k * (1 + X) ^ (M - k)).coeff l) ^ 2 *
          z ^ (2 * l) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [D, mul_pow, mul_assoc]
    _ = _ := by rw [h, ← mul_assoc, mul_pow (4 : ℝ), ← mul_assoc, hs]

/-- At tilt one, the energy is exactly four times the central coefficient. -/
theorem sum_sq {M k : ℕ} (hk : k ≤ M) :
    ∑ l ∈ range (M + 1), D M k l ^ 2 = 4 * mass k (M - k) := by
  simpa [center_zero] using sum_sq_tilt_eq hk one_ne_zero

/-- The weighted energy bound in terms of the explicit central binomial formula. -/
theorem sum_sq_tilt_mass {M k : ℕ} (hk : k ≤ M) {z : ℝ} (hz : 1 ≤ z) :
    ∑ l ∈ range (M + 1), D M k l ^ 2 * z ^ (2 * l) ≤ J z ^ M * (4 * mass k (M - k)) := by
  have hz' : 0 < z := lt_of_lt_of_le zero_lt_one hz
  let t := (z - 1) ^ 2 / (4 * z)
  have ht : 0 ≤ t := div_nonneg (sq_nonneg _) (by positivity)
  have hd : z * (1 + 4 * t) = J z := by
    unfold t J
    rw [mul_add, ← mul_assoc z 4, mul_comm z 4, mul_div_cancel₀ _ (by positivity)]
    ring
  rw [sum_sq_tilt_eq hk hz'.ne']
  refine (mul_le_mul_of_nonneg_left (center_le k (M - k) ht) (by positivity :
    0 ≤ 4 * z ^ M)).trans_eq ?_
  rw [Nat.add_sub_of_le hk, ← hd, mul_pow]
  ring

/-- The polynomial tilt inequality for all admissible sign counts. -/
theorem sum_sq_tilt {M k : ℕ} (hk : k ≤ M) {z : ℝ} (hz : 1 ≤ z) :
    ∑ l ∈ range (M + 1), D M k l ^ 2 * z ^ (2 * l) ≤
      J z ^ M * ∑ l ∈ range (M + 1), D M k l ^ 2 := by
  rw [sum_sq hk]
  exact sum_sq_tilt_mass hk hz

end CollatzLocal.Five.Tilt
end
