module

public import Level.Five.TiltMass
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A coefficient bound for two perturbed quadratic factors

Use the outer variable of a bivariate polynomial for the perturbation.
Its formal derivative reduces one exponent and introduces a single
factor of the inner variable, preserving the middle coefficient.
-/

@[expose] public section
namespace CollatzLocal.Five.Tilt

open Polynomial Finset

noncomputable def U : ℝ[X] := -(C ((4 : ℝ)⁻¹) * (1 - X) ^ 2)
noncomputable def V : ℝ[X] := C ((4 : ℝ)⁻¹) * (1 + X) ^ 2

noncomputable def center (a b : ℕ) (t : ℝ) : ℝ :=
  ((U + C t * X) ^ a * (V + C t * X) ^ b).coeff (a + b)

private theorem factors_add : U + V = X := by
  unfold U V
  calc
    _ = C ((4 : ℝ)⁻¹) * (C 4 * X) := by rw [map_ofNat]; ring
    _ = _ := by rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ (by norm_num), map_one, one_mul]

private theorem center_split (a b : ℕ) :
    center (a + 1) b 0 + center a (b + 1) 0 = center a b 0 := by
  simp only [center, map_zero, zero_mul, add_zero, Nat.add_right_comm a 1 b,
    ← Nat.add_assoc a b 1, ← coeff_add]
  rw [show U ^ (a + 1) * V ^ b + U ^ a * V ^ (b + 1) = U ^ a * V ^ b * (U + V) by
    rw [pow_succ, pow_succ]; ring, factors_add, coeff_mul_X]

/-- The unperturbed middle coefficient has the central binomial formula. -/
theorem center_zero (a b : ℕ) : center a b 0 = mass a b := by
  induction a generalizing b with
  | zero =>
    simp only [center, map_zero, zero_mul, add_zero, pow_zero, one_mul, Nat.zero_add,
      V, mul_pow, ← C_pow, ← pow_mul, coeff_C_mul, coeff_one_add_X_pow, inv_pow, mass_zero_left]
  | succ a ih =>
    apply add_right_cancel (b := center a (b + 1) 0)
    rw [center_split, ih, ih, mass_split]

private noncomputable def perturbed (a b : ℕ) : ℝ[X][X] :=
  (C U + C X * X) ^ a * (C V + C X * X) ^ b

private noncomputable def entry (a b n : ℕ) : ℝ :=
  ((perturbed a b).coeff n).coeff (a + b)

private theorem perturbed_eval (a b : ℕ) (t : ℝ) :
    ((perturbed a b).eval (C t)).coeff (a + b) = center a b t := by
  simp only [perturbed, center, eval_mul, eval_pow, eval_add, eval_X, eval_C,
    mul_comm (X : ℝ[X]) (C t)]

private theorem derivative_perturbed (a b : ℕ) :
    derivative (perturbed a b) =
      C (a : ℝ[X]) * (C X * perturbed (a - 1) b) +
      C (b : ℝ[X]) * (C X * perturbed a (b - 1)) := by
  unfold perturbed
  rw [derivative_mul, derivative_pow, derivative_pow, map_add, map_add,
    derivative_C, derivative_C, derivative_C_mul_X]
  ring

private theorem entry_step {a b m : ℕ} (hs : a + b = m + 1) (n : ℕ) :
    entry a b (n + 1) * ((n : ℝ) + 1) =
      a * entry (a - 1) b n + b * entry a (b - 1) n := by
  have h := congrArg (fun p : ℝ[X][X] => (p.coeff n).coeff (m + 1))
    (derivative_perturbed a b)
  simp only [coeff_derivative, ← Nat.cast_succ, coeff_mul_natCast, coeff_add,
    coeff_C_mul, coeff_natCast_mul, coeff_X_mul] at h
  rw [Nat.cast_succ] at h
  unfold entry
  rw [hs, h]
  congr 1
  · by_cases ha : a = 0
    · simp [ha]
    rw [show a - 1 + b = m by omega]
  · by_cases hb : b = 0
    · simp [hb]
    rw [show a + (b - 1) = m by omega]

private noncomputable def major (m n : ℕ) : ℝ := (m.choose n : ℝ) * 4 ^ n

private theorem major_nonneg (m n : ℕ) : 0 ≤ major m n := by
  unfold major
  positivity

private theorem major_step (m n : ℕ) :
    major (m + 1) (n + 1) * ((n : ℝ) + 1) = 4 * ((m : ℝ) + 1) * major m n := by
  have h : ((m : ℝ) + 1) * (m.choose n : ℝ) =
      ((m + 1).choose (n + 1) : ℝ) * ((n : ℝ) + 1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq m n
  unfold major
  rw [mul_right_comm, ← h, pow_succ]
  ring

private theorem lower_term {a b m : ℕ} (hs : a + b = m + 1) (n : ℕ) :
    a * (mass (a - 1) b * major (a - 1 + b) n) ≤
      2 * ((m : ℝ) + 1) * mass a b * major m n := by
  cases a with
  | zero =>
    rw [Nat.cast_zero, zero_mul]
    exact mul_nonneg (mul_nonneg (by positivity) (mass_nonneg _ _)) (major_nonneg _ _)
  | succ a =>
    have hm : m = a + b := by omega
    subst m
    rw [Nat.succ_sub_one, Nat.cast_succ, Nat.cast_add, mass_succ_left, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (major_nonneg _ _)
    apply mul_le_mul_of_nonneg_right _ (mass_nonneg _ _)
    rw [two_mul]
    exact add_le_add_left (le_add_of_nonneg_right (Nat.cast_nonneg _)) _

private theorem entry_bound (a b n : ℕ) :
    entry a b n ≤ mass a b * major (a + b) n := by
  induction n generalizing a b with
  | zero =>
    have h := perturbed_eval a b 0
    rw [map_zero, ← coeff_zero_eq_eval_zero, center_zero] at h
    simp only [entry, h, major, Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one]
    exact le_rfl
  | succ n ih =>
    rcases h : a + b with _ | m
    · have ha : a = 0 := by omega
      have hb : b = 0 := by omega
      subst a b
      simp [entry, perturbed, coeff_one, major]
    apply le_of_mul_le_mul_right _ (by positivity : (0 : ℝ) < (n : ℝ) + 1)
    rw [entry_step h, mul_assoc (mass a b), major_step]
    have h₁ := lower_term h n
    have h₂ := lower_term ((Nat.add_comm b a).trans h) n
    rw [mass_comm (b - 1) a, Nat.add_comm (b - 1) a, mass_comm b a] at h₂
    refine (add_le_add (mul_le_mul_of_nonneg_left (ih _ _) (Nat.cast_nonneg _))
      (mul_le_mul_of_nonneg_left (ih _ _) (Nat.cast_nonneg _))).trans ?_
    exact (add_le_add h₁ h₂).trans_eq (by ring)

/-- The derivative comparison gives the bound for every nonnegative perturbation. -/
theorem center_le (a b : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    center a b t ≤ mass a b * (1 + 4 * t) ^ (a + b) := by
  let p : ℝ[X] := (1 + X) ^ (a + b)
  let N := max (perturbed a b).natDegree p.natDegree + 1
  have hq : (perturbed a b).natDegree < N := Nat.lt_succ_of_le (le_max_left _ _)
  have hp : p.natDegree < N := Nat.lt_succ_of_le (le_max_right _ _)
  have he : (1 + 4 * t) ^ (a + b) = p.eval (4 * t) := by simp [p]
  rw [← perturbed_eval, eval_eq_sum_range' hq, finsetSum_coeff, he, eval_eq_sum_range' hp,
    Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n _
  dsimp only [p]
  rw [← C_pow, coeff_mul_C, coeff_one_add_X_pow, mul_pow]
  refine (mul_le_mul_of_nonneg_right (entry_bound a b n) (pow_nonneg ht n)).trans_eq ?_
  unfold major
  ring

end CollatzLocal.Five.Tilt
end
