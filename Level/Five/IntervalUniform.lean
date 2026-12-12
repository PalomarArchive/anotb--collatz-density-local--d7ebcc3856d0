module

public import Level.Five.IntervalProduct

/-!
# Entropy near the end of a cyclic sweep

If the first D steps are distinct, each consecutive block of D indices
contributes at most the full mass to any given output. Covering M indices
by complete blocks gives an upper bound on every atom. This bounds the
entropy deficit directly, with no dependence on the log of the group size.
-/

@[expose] public section

namespace FourRoute
open Finset Real

variable {α : Type*} [Fintype α] {p : α → ℝ}

/-- Entropy is at least minus the logarithm of an upper bound on the atoms. -/
theorem ent_ge_neg_log_of_bound (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1)
    {b : ℝ} (hb : ∀ x, p x ≤ b) : -log b ≤ ent p := by
  calc
    _ = ∑ x, p x * (-log b) := by rw [← sum_mul, hs, one_mul]
    _ ≤ ent p := by
      refine sum_le_sum fun x _ => ?_
      rcases (hp x).eq_or_lt with h | h
      · simp [← h]
      change p x * (-log b) ≤ -p x * log (p x)
      rw [neg_mul, ← mul_neg]
      exact mul_le_mul_of_nonneg_left (neg_le_neg (log_le_log h (hb x))) h.le

variable [AddCommGroup α] {B : α} {D M : ℕ}

/-- Each block of D independent indices samples distinct elements. -/
theorem interval_block_le (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1)
    (hB : Set.InjOn (fun i : ℕ => i • B) ↑(range D)) (y : α) (k : ℕ) :
    (∑ i ∈ range D, p (y - (k + i) • B)) ≤ 1 := by
  classical
  let f := fun i : ℕ => y - (k + i) • B
  have hinj : Set.InjOn f ↑(range D) := by
    intro i hi j hj hij
    simp only [f, add_nsmul, sub_right_inj, add_right_inj] at hij
    exact hB hi hj hij
  calc
    _ = ∑ x ∈ (range D).image f, p x := (sum_image hinj).symm
    _ ≤ ∑ x, p x := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => hp x)
    _ = _ := hs

/-- An incomplete block is covered by one more complete block. -/
theorem convolve_interval_le_blocks (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1)
    (hB : Set.InjOn (fun i : ℕ => i • B) ↑(range D)) (hD : 0 < D) (hM : 0 < M)
    (y : α) : convolve p (interval B M) y ≤ (1 + (D : ℝ) / M) / D := by
  have hd : (0 : ℝ) < D := by exact_mod_cast hD
  have hm : (0 : ℝ) < M := by exact_mod_cast hM
  have hsum : (∑ i ∈ range M, p (y - i • B)) ≤ ((M / D : ℕ) : ℝ) + 1 := by
    calc
      _ ≤ ∑ i ∈ range (D * (M / D + 1)), p (y - i • B) :=
        sum_le_sum_of_subset_of_nonneg (range_mono (Nat.lt_mul_div_succ M hD).le)
          (fun _ _ _ => hp _)
      _ = ∑ j ∈ range (M / D + 1), ∑ i ∈ range D, p (y - (D * j + i) • B) :=
        sum_range_blocks (fun i => p (y - i • B)) _ _
      _ ≤ ∑ _j ∈ range (M / D + 1), (1 : ℝ) :=
        sum_le_sum fun j _ => interval_block_le hp hs hB y (D * j)
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one]
  rw [convolve_interval]
  refine (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ (M : ℝ)⁻¹)).trans ?_
  have hdiv : (D : ℝ) * ((M / D : ℕ) : ℝ) ≤ M := by exact_mod_cast Nat.mul_div_le M D
  field_simp
  linarith only [hdiv]

/-- A generating step has D equal to the group cardinality. This version
also applies to shorter injective runs. -/
theorem ent_convolve_interval_deficit_le_log (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1)
    (hB : Set.InjOn (fun i : ℕ => i • B) ↑(range D)) (hD : 0 < D) (hM : 0 < M) :
    log D - ent (convolve p (interval B M)) ≤ log (1 + (D : ℝ) / M) := by
  have htot : ∑ y, convolve p (interval B M) y = 1 := by
    rw [sum_convolve, sum_interval B hM, hs, one_mul]
  have h := ent_ge_neg_log_of_bound (convolve_nonneg hp (interval_nonneg B M)) htot
    (convolve_interval_le_blocks hp hs hB hD hM)
  rw [log_div (by positivity) (by positivity)] at h
  linarith only [h]

theorem ent_convolve_interval_deficit_le (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1)
    (hB : Set.InjOn (fun i : ℕ => i • B) ↑(range D)) (hD : 0 < D) (hM : 0 < M) :
    log D - ent (convolve p (interval B M)) ≤ (D : ℝ) / M := by
  refine (ent_convolve_interval_deficit_le_log hp hs hB hD hM).trans ?_
  refine (log_le_sub_one_of_pos (by positivity)).trans_eq ?_
  ring

end FourRoute
end
