module

public import Level.Five.KrawDefs
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic.Ring

/-!
# Inversion and orthogonality of the count polynomials

Substitute the two linear factors into the homogeneous expansion of a
row. This recovers the monomial indexed by its weight, even at the
point where the ratio of the factors would be undefined. A bivariate
binomial expansion gives orthogonality under the fair count law.
-/

@[expose] public section
namespace CollatzLocal.Five.Kraw

open Polynomial Finset

private noncomputable def transform (p : ℝ[X]) (n : ℕ) : ℝ[X] :=
  ∑ i ∈ range (n + 1), C (p.coeff i) * (1 - X) ^ i * (1 + X) ^ (n - i)

private theorem transform_add (p q : ℝ[X]) (n : ℕ) :
    transform (p + q) n = transform p n + transform q n := by
  simp only [transform, coeff_add, map_add, add_mul, Finset.sum_add_distrib]

private theorem transform_sub (p q : ℝ[X]) (n : ℕ) :
    transform (p - q) n = transform p n - transform q n := by
  simp only [transform, coeff_sub, map_sub, sub_mul, Finset.sum_sub_distrib]

private theorem transform_lift {p : ℝ[X]} {n : ℕ} (hp : p.natDegree ≤ n) :
    transform p (n + 1) = transform p n * (1 + X) := by
  rw [transform, transform, Finset.sum_range_succ,
    coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le hp), map_zero, zero_mul, zero_mul,
    add_zero, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Nat.succ_sub (mem_range_succ_iff.mp hi), pow_succ]
  ring

private theorem transform_shift (p : ℝ[X]) (n : ℕ) :
    transform (p * X) (n + 1) = transform p n * (1 - X) := by
  rw [transform, transform, Finset.sum_range_succ', coeff_mul_X_zero, map_zero, zero_mul,
    zero_mul, add_zero, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_mul_X, Nat.add_sub_add_right, pow_succ]
  ring

private theorem degree_pow {p : ℝ[X]} (hp : p.natDegree ≤ 1) (n : ℕ) :
    (p ^ n).natDegree ≤ n :=
  (natDegree_pow_le_of_le n hp).trans_eq (Nat.mul_one n)

private theorem transform_powers (a b : ℕ) :
    transform ((1 + X) ^ a * (1 - X) ^ b) (a + b) = C ((2 : ℝ) ^ (a + b)) * X ^ b := by
  have hm : (1 - X : ℝ[X]).natDegree ≤ 1 := (natDegree_sub_le _ _).trans (by simp)
  have hp : (1 + X : ℝ[X]).natDegree ≤ 1 := (natDegree_add_le _ _).trans (by simp)
  induction a with
  | zero =>
    rw [Nat.zero_add, pow_zero, one_mul]
    induction b with
    | zero => simp [transform]
    | succ b ih =>
      rw [pow_succ, mul_sub, mul_one, transform_sub, transform_lift (degree_pow hm b),
        transform_shift, ih, pow_succ, map_mul, map_ofNat, pow_succ]
      ring
  | succ a ih =>
    have h := natDegree_mul_le_of_le (degree_pow hp a) (degree_pow hm b)
    rw [Nat.succ_add, pow_succ, mul_right_comm, mul_add, mul_one,
      transform_add, transform_lift h, transform_shift, ih, pow_succ, map_mul, map_ofNat]
    ring

/-- Recover a monomial using the coefficients of its row. -/
theorem monomial_eq {r d : ℕ} (hd : d ≤ r) :
    (X : ℝ[X]) ^ d = C (((2 : ℝ) ^ r)⁻¹) *
      ∑ i ∈ range (r + 1), C (K r d i) * (1 - X) ^ i * (1 + X) ^ (r - i) := by
  have h := transform_powers (r - d) d
  rw [Nat.sub_add_cancel hd] at h
  change (X : ℝ[X]) ^ d = C (((2 : ℝ) ^ r)⁻¹) * transform ((1 + X) ^ (r - d) * (1 - X) ^ d) r
  rw [h, ← mul_assoc, ← map_mul, inv_mul_cancel₀ (pow_ne_zero _ (by norm_num)), map_one, one_mul]

/-- Include the sign bit and the remaining unrestricted bits. -/
theorem prefix_eq {M r d : ℕ} (hM : r + 1 ≤ M) (hd : d ≤ r) :
    (X : ℝ[X]) ^ d * (1 - X) * (1 + X) ^ (M - 1 - r) =
      C (((2 : ℝ) ^ r)⁻¹) * ∑ i ∈ range (r + 1),
        C (K r d i) * ((1 - X) ^ (i + 1) * (1 + X) ^ (M - (i + 1))) := by
  rw [monomial_eq hd, mul_assoc (C _), mul_assoc (C _), Finset.sum_mul, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := mem_range_succ_iff.mp hi
  rw [show M - (i + 1) = r - i + (M - 1 - r) by omega, pow_add, pow_succ]
  ring

/-- Signed mass for one fixed suffix word, before multiplying by its phase. -/
theorem word_mass_eq {M r d : ℕ} (hM : r + 1 ≤ M) (hd : d ≤ r) (l : ℕ) :
    ((2 : ℝ) ^ M)⁻¹ *
      ((X ^ d * (1 - X) * (1 + X) ^ (M - 1 - r) : ℝ[X]).coeff l) =
      ((2 : ℝ) ^ (r + 1))⁻¹ * ∑ i ∈ range (r + 1), K r d i * Tilt.D M (i + 1) l := by
  rw [prefix_eq hM hd, coeff_C_mul, finsetSum_coeff, pow_succ (2 : ℝ) r, mul_inv_rev]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_C_mul, Tilt.D]
  ring

/-- Zero-extended difference of the two count rows for the sign bit. -/
theorem word_mass_choose {M r d : ℕ} (hM : r + 1 ≤ M) (hd : d ≤ r) (l : ℕ) :
    ((2 : ℝ) ^ M)⁻¹ *
      ((if d ≤ l then ((M - 1 - r).choose (l - d) : ℝ) else 0) -
       (if d + 1 ≤ l then ((M - 1 - r).choose (l - (d + 1)) : ℝ) else 0)) =
      ((2 : ℝ) ^ (r + 1))⁻¹ * ∑ i ∈ range (r + 1), K r d i * Tilt.D M (i + 1) l := by
  rw [← word_mass_eq hM hd l]
  conv_rhs =>
    rw [mul_sub, mul_one, ← pow_succ, sub_mul, coeff_sub, coeff_X_pow_mul', coeff_X_pow_mul',
      coeff_one_add_X_pow, coeff_one_add_X_pow]

private theorem generating (r : ℕ) :
    ∑ d ∈ range (r + 1), (r.choose d : ℝ[X][X]) * (C (row r d) * (row r d).map C) =
      ((2 ^ r : ℕ) : ℝ[X][X]) * ((1 + X : ℝ[X][X]) ^ r).comp (C X * X) := by
  let u : ℝ[X][X] := (1 - C X) * (1 - X)
  let v : ℝ[X][X] := (1 + C X) * (1 + X)
  have h : (2 : ℝ[X][X]) * (1 + C X * X) = u + v := by unfold u v; ring
  rw [Nat.cast_pow, Nat.cast_ofNat, pow_comp, add_comp, one_comp, X_comp, ← mul_pow, h, add_pow]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp only [u, v, row, map_mul, map_pow, map_add, map_one, map_sub, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_add, Polynomial.map_one, Polynomial.map_sub, map_X, mul_pow]
  ring

/-- Weighted orthogonality, including indices beyond the row. -/
theorem orthogonal (r i j : ℕ) :
    ∑ d ∈ range (r + 1), (r.choose d : ℝ) * (K r d i * K r d j) =
      if i = j then (2 : ℝ) ^ r * (r.choose i : ℝ) else 0 := by
  have h := congrArg (fun p : ℝ[X][X] => (p.coeff j).coeff i) (generating r)
  simp only [finsetSum_coeff, coeff_natCast_mul, coeff_C_mul, coeff_map, coeff_mul_C,
    comp_C_mul_X_coeff, coeff_one_add_X_pow, coeff_X_pow] at h
  unfold K
  rw [h]
  by_cases hij : i = j
  · subst j; simp
  · simp [hij]

/-- Unnormalized second moment of a degree over all suffix words. -/
theorem sum_K_sq (r i : ℕ) :
    ∑ d ∈ range (r + 1), (r.choose d : ℝ) * K r d i ^ 2 =
      (2 : ℝ) ^ r * (r.choose i : ℝ) := by
  simpa [sq] using orthogonal r i i

end CollatzLocal.Five.Kraw
end
