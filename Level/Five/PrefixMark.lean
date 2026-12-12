module

public import Level.Five.PrefixMarkGroup
import Mathlib.Algebra.BigOperators.Field

/-!
# Two cuts with a mark on the exact total

At a retained count the next block is charged by its packet norm times
the common continuation. A completed path is charged by its original
probability. The choice between stopping and continuing may depend on the
first count.
-/

@[expose] public section
namespace CollatzLocal.Five.Marked
open Finset CollatzPosDens CollatzLocal.Binary

/-- Cost per path after a cut. The completed branch has no shared continuation. -/
noncomputable def price (s k i : ℕ) (x : ResidueGroup s) (f : ℕ → ℂ) : ℝ :=
  if i < s then ‖continuation s k i x f‖ else 1

/-- Cost of one count in the second block, before division by `2 ^ m`. -/
noncomputable def packetPrice (s k m i j : ℕ) (x : ResidueGroup s) (f : ℕ → ℂ) : ℝ :=
  (if i + j < s then ‖packet s m j (3 ^ i * (x * ((2 : ResidueGroup s)⁻¹) ^ k))‖
   else (m.choose j : ℝ)) * price s (k + m) (i + j) x f

theorem price_nonneg (s k i : ℕ) (x : ResidueGroup s) (f : ℕ → ℂ) : 0 ≤ price s k i x f := by
  unfold price
  split <;> positivity

theorem Bounded.price_le_one {f : ℕ → ℂ} (hf : Bounded f) (s k i : ℕ) (x : ResidueGroup s) :
    price s k i x f ≤ 1 := by
  unfold price
  split
  · exact hf.norm_continuation_le_one _ _ _ _
  · exact le_rfl

theorem Bound.price_le {s i : ℕ} {C : ℝ} (h : Bound (s - i) C)
    (hi : i < s) (k : ℕ) {x : ResidueGroup s} (hx : IsUnit x) {f : ℕ → ℂ} (hf : Bounded f) :
    price s k i x f ≤ C := by
  rw [price, ite_eq_left hi]
  exact h.continuation_le hi.le k hx hf

theorem packetPrice_eq {s i j : ℕ} (hij : i + j < s) (k m : ℕ) (x : ResidueGroup s)
    (f : ℕ → ℂ) :
    packetPrice s k m i j x f =
      ‖packet s m j (3 ^ i * (x * ((2 : ResidueGroup s)⁻¹) ^ k))‖ *
        price s (k + m) (i + j) x f := by
  rw [packetPrice, ite_eq_left hij]

theorem packetPrice_le (s k m i j : ℕ) (x : ResidueGroup s) (f : ℕ → ℂ) :
    packetPrice s k m i j x f ≤ (m.choose j : ℝ) * price s (k + m) (i + j) x f := by
  rw [packetPrice]
  apply mul_le_mul_of_nonneg_right _ (price_nonneg ..)
  split
  · exact norm_packet_le ..
  · exact le_rfl

/-- Upper bound by the first-cut binomial average. -/
theorem norm_dft_le (s k : ℕ) (x : ResidueGroup s) {f : ℕ → ℂ} (hf : Bounded f) :
    ‖dft s x f‖ ≤ ∑ i ∈ range (k + 1), (k.choose i : ℝ) / 2 ^ k * price s k i x f := by
  have h := congrArg norm (grouped s k x hf)
  rw [norm_mul, norm_pow, Complex.norm_ofNat] at h
  calc
    _ ≤ (∑ i ∈ range (k + 1), (k.choose i : ℝ) * price s k i x f) / 2 ^ k := by
      rw [le_div_iff₀ (by positivity), mul_comm, h]
      refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
      rw [price]
      split
      · rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (norm_packet_le ..) (norm_nonneg _)
      · rw [mul_one]
        exact hf.norm_fiber_le ..
    _ = _ := by
      rw [sum_div]
      exact sum_congr rfl fun _ _ => (div_mul_eq_mul_div ..).symm

/-- A second cut is valid for all first counts. If the first cut already
exhausted the depth then all the second-block weights sum to one. -/
theorem price_cut_le (s k m i : ℕ) (x : ResidueGroup s) {f : ℕ → ℂ} (hf : Bounded f) :
    price s k i x f ≤ (∑ j ∈ range (m + 1), packetPrice s k m i j x f) / 2 ^ m := by
  rw [le_div_iff₀ (by positivity), mul_comm]
  by_cases hi : i < s
  · have h := congrArg norm (grouped_after s k i m x hf)
    rw [norm_mul, norm_pow, Complex.norm_ofNat] at h
    rw [price, ite_eq_left hi, h]
    refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
    rw [packetPrice, price]
    split
    · exact (norm_mul ..).le
    · rw [mul_one]
      exact (hf.shift k).norm_fiber_le ..
  · have hj (j : ℕ) : ¬ i + j < s := by omega
    simp only [packetPrice, price, ite_eq_right hi, ite_eq_right (hj _), mul_one]
    exact_mod_cast (Nat.sum_range_choose m).symm.le

/-- The scale `P` may include a common comparison factor. Each first count may
choose the cheaper of the direct estimate and the sum over the second cut. -/
theorem two_cuts_le {s k m : ℕ} (x : ResidueGroup s) {f : ℕ → ℂ} (hf : Bounded f)
    {P : ℝ} (hP : 0 ≤ P) {A B : ℕ → ℝ}
    (ha : ∀ i, i ≤ k → P * price s k i x f ≤ A i)
    (hb : ∀ i, i ≤ k →
      (∑ j ∈ range (m + 1), P * packetPrice s k m i j x f) / 2 ^ m ≤ B i) :
    P * ‖dft s x f‖ ≤ ∑ i ∈ range (k + 1), (k.choose i : ℝ) / 2 ^ k * min (A i) (B i) := by
  refine (mul_le_mul_of_nonneg_left (norm_dft_le s k x hf) hP).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [mul_left_comm]
  have h := mem_range_succ_iff.mp hi
  refine mul_le_mul_of_nonneg_left (le_min (ha i h) ?_) (by positivity)
  refine (mul_le_mul_of_nonneg_left (price_cut_le s k m i x hf) hP).trans ?_
  rw [← mul_div_assoc, mul_sum]
  exact hb i h

/-- The unscaled minimum estimate uses the exact packet prices. -/
theorem two_cuts (s k m : ℕ) (x : ResidueGroup s) {f : ℕ → ℂ} (hf : Bounded f) :
    ‖dft s x f‖ ≤ ∑ i ∈ range (k + 1), (k.choose i : ℝ) / 2 ^ k *
      min (price s k i x f) ((∑ j ∈ range (m + 1), packetPrice s k m i j x f) / 2 ^ m) := by
  refine (norm_dft_le s k x hf).trans (sum_le_sum fun i _ => ?_)
  exact mul_le_mul_of_nonneg_left (le_min le_rfl (price_cut_le s k m i x hf)) (by positivity)

end CollatzLocal.Five.Marked
end
