module

public import Level.Five.SwapErrorPair
public import Level.Five.SwapWordMoment

/-!
# The cost of a signed suffix grouped by its number of ones

For a count still leaving four digits, keep the signed sum. The other
counts use the raw charge. The mean of the signs supplies the main term
and the weighted movement pays for the change of phase.
-/

@[expose] public section

namespace CollatzLocal.Five.Swap

open Finset CollatzLocal.Binary CollatzPosDens.Level.FixedTime

noncomputable def signedSum (m l : ℕ) (f : BWord → ℂ) : ℂ :=
  ∑ v ∈ part m l, (-1 : ℂ) ^ num v * f v

private theorem signedSum_identity (m l : ℕ) (f : BWord → ℂ) :
    (m : ℂ) * signedSum m l f =
      ((m : ℂ) - 2 * l) * (∑ v ∈ part m l, f v) + ∑ v ∈ part m l, deviation v * f v := by
  rw [signedSum, mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro v hv
  obtain ⟨hv, he⟩ := mem_filter.mp hv
  rw [deviation, mem_allWords.mp hv, he]
  ring

private theorem sign_norm {m : ℕ} (hm : 0 < m) (l : ℕ) :
    ‖(m : ℂ) - 2 * l‖ = (m : ℝ) * |1 - 2 * (l : ℝ) / m| := by
  have hp : (0 : ℝ) < m := by exact_mod_cast hm
  calc
    _ = |(m : ℝ) - 2 * l| := by
      rw [← Real.norm_eq_abs, ← Complex.norm_real]
      push_cast
      rfl
    _ = |(m : ℝ) * (1 - 2 * (l : ℝ) / m)| := by
      rw [mul_sub, mul_one, mul_div_cancel₀ _ hp.ne']
    _ = _ := by rw [abs_mul, abs_of_pos hp]

theorem Controls.signedSum_le {m : ℕ} {K : ℝ} {f : BWord → ℂ}
    (h : Controls m (fun _ => K) f) (hm : 0 < m) (hf : ∀ v ∈ allWords m, ‖f v‖ ≤ 1)
    (l : ℕ) :
    ‖signedSum m l f‖ ≤ (m.choose l : ℝ) * |1 - 2 * (l : ℝ) / m| +
      K * (∑ v ∈ part m l, movement v) / m := by
  have hp : (0 : ℝ) < m := by exact_mod_cast hm
  have hc : ‖∑ v ∈ part m l, f v‖ ≤ (m.choose l : ℝ) := by
    refine (norm_sum_le _ _).trans ((sum_le_sum
      (fun v hv => hf v (mem_filter.mp hv).1)).trans_eq ?_)
    rw [sum_const, nsmul_eq_mul, mul_one]
    exact congrArg (fun u : ℕ => (u : ℝ)) (show (part m l).card = m.choose l from bin_card m l)
  apply le_of_mul_le_mul_left _ hp
  calc
    _ = ‖(m : ℂ) * signedSum m l f‖ := by rw [norm_mul, Complex.norm_natCast]
    _ ≤ ‖(m : ℂ) - 2 * l‖ * (m.choose l : ℝ) +
        K * (∑ v ∈ part m l, movement v) := by
      rw [signedSum_identity]
      refine (norm_add_le _ _).trans (add_le_add ?_ (h.part_bound l))
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left hc (norm_nonneg _)
    _ = _ := by rw [sign_norm hm, mul_add, mul_div_cancel₀ _ hp.ne']; ring

noncomputable def countPrice (m d l : ℕ) (f : BWord → ℂ) : ℝ :=
  if 4 ≤ d - l then ‖signedSum m l f‖ else (m.choose l : ℝ) * R (d - l)

theorem Controls.countPrice_le {m : ℕ} {K : ℝ} {f : BWord → ℂ}
    (h : Controls m (fun _ => K) f) (hm : 0 < m) (hf : ∀ v ∈ allWords m, ‖f v‖ ≤ 1)
    (hK : 0 ≤ K) (d l : ℕ) :
    t ^ l * countPrice m d l f / 2 ^ m ≤ p m l * t ^ l *
      (if 4 ≤ d - l then |1 - 2 * (l : ℝ) / m| else R (d - l)) +
      K * (∑ v ∈ part m l, t ^ ones v * movement v) / m / 2 ^ m := by
  have he : ∑ v ∈ part m l, t ^ ones v * movement v =
      t ^ l * ∑ v ∈ part m l, movement v := by
    rw [mul_sum]
    exact sum_congr rfl fun v hv => by rw [(mem_filter.mp hv).2]
  have ht := t_pos
  rw [he, countPrice, p]
  split_ifs
  · refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (h.signedSum_le hm hf l)
      (pow_nonneg ht.le _)) (by positivity : (0 : ℝ) ≤ 2 ^ m)).trans_eq ?_
    ring
  · have hmv : 0 ≤ ∑ v ∈ part m l, movement v :=
      sum_nonneg fun _ _ => movement_nonneg _
    refine le_add_of_le_of_nonneg ?_ (by positivity)
    exact le_of_eq (by ring)

theorem movement_fibers (m : ℕ) :
    (∑ l ∈ range (m + 1), ∑ v ∈ part m l, t ^ ones v * movement v) = movementSum m := by
  have hm : ∀ v ∈ allWords m, ones v ∈ range (m + 1) := by
    intro v hv
    exact mem_range.mpr (Nat.lt_succ_of_le ((ones_le_length v).trans_eq (mem_allWords.mp hv)))
  exact sum_fiberwise_of_maps_to hm _

theorem Controls.grouped_le {m : ℕ} {K : ℝ} {f : BWord → ℂ}
    (h : Controls m (fun _ => K) f) (hm : 0 < m) (hf : ∀ v ∈ allWords m, ‖f v‖ ≤ 1)
    (hK : 0 ≤ K) (d : ℕ) :
    (∑ l ∈ range (m + 1), t ^ l * countPrice m d l f) / 2 ^ m ≤
      A m d + K * movementSum m / m / 2 ^ m := by
  rw [sum_div]
  refine (sum_le_sum (fun l _ => h.countPrice_le hm hf hK d l)).trans_eq ?_
  rw [sum_add_distrib, ← sum_div, ← sum_div, ← mul_sum, movement_fibers, A]

end CollatzLocal.Five.Swap
end
