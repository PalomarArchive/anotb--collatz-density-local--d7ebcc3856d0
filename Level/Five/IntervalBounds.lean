module

public import Level.Five.IntervalAdd
public import Level.Five.IntervalRound
public import Level.Five.IntervalUniform

/-!
# Uniform error bounds for the sweep intervals

The logarithm bound uses a tangent at 2^60. The resulting rounding
estimate holds for every finite abelian group, even when the number
of group elements is much larger than the interval length.
-/

@[expose] public section

namespace FourRoute
open Finset Real

variable {α : Type*} [Fintype α] [AddCommGroup α] {p : α → ℝ} {B : α}
variable {M R D K : ℕ}

private theorem small_ratio (hM : 0 < M) (h : 2 ^ 60 * D ≤ M) :
    (D : ℝ) / M ≤ 1 / 10 ^ 11 := by
  have hc : 10 ^ 11 * D ≤ M := (Nat.mul_le_mul_right D (by decide : 10 ^ 11 ≤ 2 ^ 60)).trans h
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm]
  exact_mod_cast hc

theorem ent_convolve_interval_short (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1)
    (B : α) (hR : 0 < R) (hM : 2 ^ 60 * R ≤ M) :
    ent (convolve (convolve p (interval B M)) (interval B R)) -
      ent (convolve p (interval B M)) ≤ 1 / 10 ^ 11 := by
  have hm : 0 < M := lt_of_lt_of_le (by positivity) hM
  exact (ent_convolve_interval_add_le_ratio hp hs B hm hR).trans (small_ratio hm hM)

/-- For a generator use D equal to the cardinality of the group. -/
theorem ent_convolve_interval_large (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1)
    (hB : Set.InjOn (fun i : ℕ => i • B) ↑(range D)) (hD : 0 < D)
    (hM : 2 ^ 290 * D ≤ M) :
    log D - ent (convolve p (interval B M)) ≤ 1 / 10 ^ 11 := by
  have hm : 0 < M := lt_of_lt_of_le (by positivity) hM
  have h : 2 ^ 60 * D ≤ M :=
    (Nat.mul_le_mul_right D (Nat.pow_le_pow_right (by decide) (by decide))).trans hM
  exact (ent_convolve_interval_deficit_le hp hs hB hD hm).trans (small_ratio hm h)

private theorem log_linear {m : ℝ} (hm : 2 ^ 120 ≤ m) : log m ≤ m / 2 ^ 59 := by
  have hm' : 0 < m := lt_of_lt_of_le (by positivity) hm
  have h := log_le_sub_one_of_pos (by positivity : 0 < m / 2 ^ 60)
  rw [log_div hm'.ne' (by positivity)] at h
  have h2 := log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2 ^ 60)
  norm_num at h h2 hm ⊢
  linarith only [h, h2, hm]

private theorem error_round (hM : 2 ^ 300 ≤ M) (hK : 0 < K) (hKM : K ≤ M)
    (hd : M ≤ K + 81) : (1 - (K : ℝ) / M) * log K ≤ 1 / 10 ^ 11 := by
  have hm : (0 : ℝ) < M := by exact_mod_cast hK.trans_le hKM
  have h120 : 2 ^ 120 ≤ M := by omega
  have hc : (M : ℝ) ≤ K + (81 : ℝ) := by exact_mod_cast hd
  have hl := (log_le_log (by positivity : (0 : ℝ) < K) (by exact_mod_cast hKM : (K : ℝ) ≤ M)).trans
    (log_linear (by exact_mod_cast h120))
  have ht : 0 ≤ 1 - (K : ℝ) / M :=
    sub_nonneg.mpr ((div_le_one hm).mpr (by exact_mod_cast hKM))
  calc
    _ ≤ (1 - (K : ℝ) / M) * ((M : ℝ) / 2 ^ 59) := mul_le_mul_of_nonneg_left hl ht
    _ = ((M : ℝ) - K) / 2 ^ 59 := by field_simp
    _ ≤ _ := by linarith only [hc]

theorem ent_convolve_interval_round (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1)
    (B : α) (hM : 2 ^ 300 ≤ M) :
    ent (convolve p (interval B (81 * (M / 81)))) ≤
      ent (convolve p (interval B M)) + 1 / 10 ^ 11 := by
  have hk : 0 < 81 * (M / 81) := by omega
  have hle := Nat.mul_div_le M 81
  apply sub_le_iff_le_add'.mp
  exact (ent_convolve_interval_trunc_le hp hs B hk hle).trans (error_round hM hk hle (by omega))

/-- Round down to a multiple of 81 and discard the first, uniform digit. -/
theorem ent_convolve_interval_round_drop (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1)
    (B : α) (hM : 2 ^ 300 ≤ M) :
    ent (convolve p (interval (81 • B) (M / 81))) ≤
      ent (convolve p (interval B M)) + 1 / 10 ^ 11 := by
  refine le_trans ?_ (ent_convolve_interval_round hp hs B hM)
  rw [convolve_interval_mul_swap]
  exact ent_convolve_interval_ge (convolve_nonneg hp (interval_nonneg _ _)) _ (by decide)

end FourRoute
end
