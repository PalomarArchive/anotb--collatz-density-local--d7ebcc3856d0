module

public import Level.Five.CrestCountRatio
public import Level.Five.Tilt
public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Positivity

/-!
# Summation of tilted count estimates

The Cauchy bound has a square root for each index `i`. A common bound
for the weighted second moments factors out of their sum. In the finite
mixture, `A x` includes the squared coefficient and the prefix moment.
-/

@[expose] public section
namespace CollatzLocal.Five.CrestCount
open Finset Tilt

/-- Sum a family of bounds on the squared norms, using the same multiplier at every index. -/
theorem sum_le {M r : ℕ} (hM : 63 ≤ M) (hr : 3 * r < 2 * M - 3) {B : ℝ} {F : ℕ → ℝ}
    (hF : ∀ i, i ≤ r → F i ≤ B * (4 * mass (i + 1) (M - (i + 1)))) :
    ∑ i ∈ range (r + 1), Real.sqrt ((r.choose i : ℝ) / 8 * F i) ≤
      L M (r + 1) * Real.sqrt B := by
  calc
    _ ≤ ∑ i ∈ range (r + 1), v M r i * Real.sqrt B := by
      refine sum_le_sum fun i hi => ?_
      have hm := mass_nonneg (i + 1) (M - (i + 1))
      rw [v, ← Real.sqrt_mul (by positivity), mul_assoc _ (4 * mass _ _), mul_comm _ B]
      exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
        (hF i (Nat.lt_succ_iff.mp (mem_range.mp hi))) (by positivity))
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (sum_v_le hM hr) (Real.sqrt_nonneg _)

/-- Single exponential weight for a fixed prefix, before its factor `z ^ j`. -/
theorem single_count_le {M r : ℕ} (hM : 63 ≤ M) (hr : 3 * r < 2 * M - 3) {z : ℝ} (hz : 1 ≤ z) :
    ∑ i ∈ range (r + 1), Real.sqrt ((r.choose i : ℝ) / 8 *
      ∑ l ∈ range (M + 1), D M (i + 1) l ^ 2 * z ^ (2 * l)) ≤
        L M (r + 1) * Real.sqrt (J z ^ M) :=
  sum_le hM hr fun i hi => sum_sq_tilt_mass (by omega : i + 1 ≤ M) hz

/-- Scalar part of the weighted count inequality. The function `w` bounds the squared
cost averaged over prefixes, and the slopes may depend on an arbitrary finite index. -/
theorem weighted_count_le {M r : ℕ} (hM : 63 ≤ M) (hr : 3 * r < 2 * M - 3)
    {ι : Type*} (s : Finset ι) (A z : ι → ℝ) (hA : ∀ x ∈ s, 0 ≤ A x) (hz : ∀ x ∈ s, 1 ≤ z x)
    {w : ℕ → ℝ} (hw : ∀ l, l ≤ M → w l ≤ ∑ x ∈ s, A x * z x ^ (2 * l)) :
    ∑ i ∈ range (r + 1), Real.sqrt ((r.choose i : ℝ) / 8 *
      ∑ l ∈ range (M + 1), D M (i + 1) l ^ 2 * w l) ≤
        L M (r + 1) * Real.sqrt (∑ x ∈ s, A x * J (z x) ^ M) := by
  apply sum_le hM hr
  intro i hi
  calc
    _ ≤ ∑ l ∈ range (M + 1), D M (i + 1) l ^ 2 * ∑ x ∈ s, A x * z x ^ (2 * l) :=
      sum_le_sum fun l hl => mul_le_mul_of_nonneg_left
        (hw l (Nat.lt_succ_iff.mp (mem_range.mp hl))) (sq_nonneg _)
    _ = ∑ x ∈ s, A x * ∑ l ∈ range (M + 1), D M (i + 1) l ^ 2 * z x ^ (2 * l) := by
      simp_rw [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun x _ => sum_congr rfl fun l _ => mul_left_comm _ _ _
    _ ≤ ∑ x ∈ s, A x * (J (z x) ^ M * (4 * mass (i + 1) (M - (i + 1)))) :=
      sum_le_sum fun x hx => mul_le_mul_of_nonneg_left
        (sum_sq_tilt_mass (by omega : i + 1 ≤ M) (hz x hx)) (hA x hx)
    _ = _ := by
      rw [sum_mul]
      exact sum_congr rfl fun x _ => (mul_assoc ..).symm

/-- One-bit factor for the second moment of an exponential weight. -/
noncomputable def S (z : ℝ) : ℝ := (1 + z ^ 2) / 2

/-- Mean squared cost for the fair prefix of length `k` and a fixed suffix count `l`. -/
noncomputable def prefixSq (k : ℕ) (W : ℕ → ℝ) (l : ℕ) : ℝ :=
  ∑ j ∈ range (k + 1), (k.choose j : ℝ) / 2 ^ k * W (j + l) ^ 2

theorem prefixSq_exp (k l : ℕ) (a z : ℝ) :
    prefixSq k (fun n => a * z ^ n) l = a ^ 2 * S z ^ k * z ^ (2 * l) := by
  rw [prefixSq, S, div_pow, div_eq_mul_inv ((1 + z ^ 2) ^ k), add_comm (1 : ℝ), add_pow,
    sum_mul, mul_sum, sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [one_pow, pow_add, mul_pow, mul_pow, ← pow_mul z j 2, Nat.mul_comm j 2,
    pow_mul z 2 j, ← pow_mul z l 2, Nat.mul_comm l 2]
  ring

/-- The maximizing weight may depend on the total count. -/
theorem prefixSq_le {M k : ℕ} {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (a z : ι → ℝ) {W : ℕ → ℝ}
    (hW : ∀ n, n ≤ k + M → |W n| ≤ s.sup' hs (fun x => a x * z x ^ n))
    {l : ℕ} (hl : l ≤ M) :
    prefixSq k W l ≤ ∑ x ∈ s, a x ^ 2 * S (z x) ^ k * z x ^ (2 * l) := by
  calc
    _ ≤ ∑ j ∈ range (k + 1), (k.choose j : ℝ) / 2 ^ k *
        ∑ x ∈ s, (a x * z x ^ (j + l)) ^ 2 := by
      refine sum_le_sum fun j hj => mul_le_mul_of_nonneg_left ?_ (by positivity)
      obtain ⟨x, hx, he⟩ := (le_sup'_iff hs).mp (hW (j + l)
        (Nat.add_le_add (mem_range_succ_iff.mp hj) hl))
      exact (sq_le_sq.mpr (he.trans (le_abs_self _))).trans
        (single_le_sum (f := fun y => (a y * z y ^ (j + l)) ^ 2) (fun _ _ => sq_nonneg _) hx)
    _ = _ := by
      simp_rw [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun x _ => prefixSq_exp k l (a x) (z x)

/-- The full scalar sum after Cauchy in the suffix and the fair prefix. -/
theorem max_count_le {M r k : ℕ} (hM : 63 ≤ M) (hr : 3 * r < 2 * M - 3)
    {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (a z : ι → ℝ) (hz : ∀ x ∈ s, 1 ≤ z x)
    {W : ℕ → ℝ} (hW : ∀ n, n ≤ k + M → |W n| ≤ s.sup' hs (fun x => a x * z x ^ n)) :
    ∑ i ∈ range (r + 1), Real.sqrt ((r.choose i : ℝ) / 8 *
      ∑ l ∈ range (M + 1), D M (i + 1) l ^ 2 * prefixSq k W l) ≤
        L M (r + 1) * Real.sqrt (∑ x ∈ s, a x ^ 2 * S (z x) ^ k * J (z x) ^ M) := by
  refine weighted_count_le hM hr s (fun x => a x ^ 2 * S (z x) ^ k) z ?_ hz
    (fun l hl => prefixSq_le hs a z hW hl)
  intro x _
  unfold S
  positivity

end CollatzLocal.Five.CrestCount
end
