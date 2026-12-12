module

public import Level.Five.PrefixMark
public import Level.Five.SwapPriceDefs
import Mathlib.Algebra.BigOperators.Field

/-!
# Fair count averages at two cuts

Splitting a word into two pieces gives the binomial convolution identity.
It allows a common omitted-count charge to be paid once on the longer
word even when the earlier cut is used for some prefix counts.
-/

@[expose] public section
namespace CollatzLocal.Five.Marked
open Finset CollatzPosDens CollatzPosDens.Level.FixedTime

noncomputable def avg (n : ℕ) (g : ℕ → ℝ) : ℝ :=
  ∑ j ∈ range (n + 1), Swap.p n j * g j

theorem avg_words (n : ℕ) (g : ℕ → ℝ) :
    avg n g = (∑ w ∈ allWords n, g (ones w)) / 2 ^ n := by
  rw [avg, Kraw.sum_words_count, sum_div]
  exact sum_congr rfl fun _ _ => div_mul_eq_mul_div ..

theorem avg_nonneg {n : ℕ} {g : ℕ → ℝ} (h : ∀ j, j ≤ n → 0 ≤ g j) : 0 ≤ avg n g := by
  refine sum_nonneg fun j hj => mul_nonneg ?_ (h _ (mem_range_succ_iff.mp hj))
  unfold Swap.p
  positivity

theorem avg_mono {n : ℕ} {f g : ℕ → ℝ} (h : ∀ j, j ≤ n → f j ≤ g j) :
    avg n f ≤ avg n g := by
  refine sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (h _ (mem_range_succ_iff.mp hj)) ?_
  unfold Swap.p
  positivity

theorem avg_add (n : ℕ) (f g : ℕ → ℝ) :
    avg n (fun i => f i + g i) = avg n f + avg n g := by
  simp only [avg, mul_add, sum_add_distrib]

theorem avg_mul (n : ℕ) (c : ℝ) (f : ℕ → ℝ) :
    avg n (fun i => c * f i) = c * avg n f := by
  rw [avg, avg, mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm ..

theorem avg_const (n : ℕ) (c : ℝ) : avg n (fun _ => c) = c := by
  rw [avg_words, sum_const, nsmul_eq_mul, card_allWords, Nat.cast_pow, Nat.cast_ofNat]
  exact mul_div_cancel_left₀ _ (by positivity)

theorem avg_pair (k M : ℕ) (f : ℕ → ℝ) :
    avg k (fun i => avg M (fun j => f (i + j))) = avg (k + M) f := by
  rw [avg_words, avg_words, Kraw.sum_words_append]
  simp_rw [avg_words, ones_append]
  rw [← sum_div, div_div, mul_comm ((2 : ℝ) ^ M), ← pow_add]

/-- Keep a complex sum on the retained words and charge the pointwise
difference by the fair count law. The common prefix phase has norm one. -/
theorem core_estimate {s d M : ℕ} (x : ResidueGroup s) {f : ℕ → ℂ} (hf : Bounded f)
    {P : ℝ} (hP : 0 ≤ P) {z : ℂ} (hz : ‖z‖ = 1) (G : BWord → ℂ) (off : ℕ → ℝ)
    (he : ∀ v ∈ allWords M,
      ‖z * (P : ℂ) * branch s d x f v - G v‖ ≤ off (ones v)) :
    P * ‖core s d x f‖ ≤
      ‖((2 : ℂ) ^ M)⁻¹ * ∑ v ∈ allWords M, G v‖ + avg M off := by
  let U := z * (P : ℂ) * core s d x f
  let V := ((2 : ℂ) ^ M)⁻¹ * ∑ v ∈ allWords M, G v
  have hu : ‖U‖ = P * ‖core s d x f‖ := by
    unfold U
    rw [norm_mul, norm_mul, hz, one_mul, Complex.norm_real, Real.norm_of_nonneg hP]
  have hv : U - V = ((2 : ℂ) ^ M)⁻¹ *
      ∑ v ∈ allWords M, (z * (P : ℂ) * branch s d x f v - G v) := by
    unfold U V
    rw [sum_sub_distrib, ← mul_sum, ← core_cut s d M x hf, mul_sub,
      mul_left_comm ((2 : ℂ) ^ M)⁻¹ (z * P),
      inv_mul_cancel_left₀ (pow_ne_zero M (by norm_num : (2 : ℂ) ≠ 0))]
  have hdiff : ‖U - V‖ ≤ avg M off := by
    rw [hv, norm_mul, norm_inv, norm_pow, Complex.norm_ofNat, avg_words, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right ((norm_sum_le _ _).trans (sum_le_sum he)) (by positivity)
  calc
    _ = ‖V + (U - V)‖ := by rw [add_comm V, sub_add_cancel, hu]
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add le_rfl hdiff)

end CollatzLocal.Five.Marked
end
