module

public import Level.Five.IntervalImage

/-!
# Rounding a length down to an initial interval

For an interval split into a prefix of length K and a suffix of length R,
concavity retains at least the fraction K/(K+R) of the entropy gain of
the prefix. The error thus depends on log K and the discarded fraction.
This estimate is uniform over the group and the initial law.
-/

@[expose] public section

namespace FourRoute
open Finset Real

variable {α : Type*} [Fintype α]

theorem ent_mix_pair {p q : α → ℝ} (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) :
    s * ent p + t * ent q ≤ ent (fun x => s * p x + t * q x) := by
  simp only [ent, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  exact concaveOn_negMulLog.2 (Set.mem_Ici.mpr (hp x)) (Set.mem_Ici.mpr (hq x)) hs ht hst

variable [AddCommGroup α] {K M R : ℕ} {p : α → ℝ}

theorem convolve_interval_split (p : α → ℝ) (B : α) (hK : 0 < K) (hR : 0 < R) :
    convolve p (interval B (K + R)) = fun y =>
      ((K : ℝ) / (K + (R : ℝ))) * convolve p (interval B K) y +
      ((R : ℝ) / (K + (R : ℝ))) * convolve p (interval B R) (y - K • B) := by
  funext y
  rw [convolve_interval, convolve_interval, convolve_interval, Nat.cast_add, sum_range_add]
  simp only [add_nsmul, sub_sub, mul_add, ← mul_assoc]
  rw [show (K : ℝ) / (K + (R : ℝ)) * (K : ℝ)⁻¹ = ((K : ℝ) + R)⁻¹ by field_simp,
      show (R : ℝ) / (K + (R : ℝ)) * (R : ℝ)⁻¹ = ((K : ℝ) + R)⁻¹ by field_simp]

theorem ent_convolve_interval_prefix (hp : ∀ x, 0 ≤ p x) (B : α)
    (hK : 0 < K) (hKM : K ≤ M) :
    ((K : ℝ) / M) * (ent (convolve p (interval B K)) - ent p) ≤
      ent (convolve p (interval B M)) - ent p := by
  rcases hKM.eq_or_lt with h | h
  · rw [← h, div_self (by positivity), one_mul]
  obtain ⟨R, hR, rfl⟩ : ∃ R, 0 < R ∧ M = K + R := ⟨M - K, by omega, by omega⟩
  have ht : (K : ℝ) / (K + (R : ℝ)) + (R : ℝ) / (K + (R : ℝ)) = 1 := by
    rw [← add_div, div_self (by positivity)]
  have hm := ent_mix_pair (convolve_nonneg hp (interval_nonneg B K))
    (fun x => convolve_nonneg hp (interval_nonneg B R) (x - K • B))
    (by positivity) (by positivity) ht
  rw [ent_shift, ← convolve_interval_split p B hK hR] at hm
  have hr := mul_le_mul_of_nonneg_left (ent_convolve_interval_ge hp B hR)
    (by positivity : 0 ≤ (R : ℝ) / (K + (R : ℝ)))
  rw [Nat.cast_add]
  linarith only [hm, hr, congrArg (· * ent p) ht]

theorem ent_convolve_interval_trunc_le (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1)
    (B : α) (hK : 0 < K) (hKM : K ≤ M) :
    ent (convolve p (interval B K)) - ent (convolve p (interval B M)) ≤
      (1 - (K : ℝ) / M) * log K := by
  have hm : (0 : ℝ) < M := by exact_mod_cast hK.trans_le hKM
  have ht : 0 ≤ 1 - (K : ℝ) / M :=
    sub_nonneg.mpr ((div_le_one hm).mpr (by exact_mod_cast hKM))
  have h := mul_le_mul_of_nonneg_left (ent_convolve_interval_le hp hs B hK) ht
  linarith only [h, ent_convolve_interval_prefix hp B hK hKM]

end FourRoute
end
