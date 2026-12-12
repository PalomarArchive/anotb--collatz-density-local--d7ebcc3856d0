module

public import Level.Five.CapacityBasic
public import Mathlib.Analysis.Convex.Jensen

/-!
# Entropy of a finite mass

For a nonnegative vector the difference between its entropy and the
entropy of its total is the total times the entropy after normalization.
This perspective is homogeneous and superadditive, including at zero.
-/

@[expose] public section

namespace FourRoute
open Finset Real

variable {α ι : Type*} [Fintype α] [Fintype ι]

/-- A finite mixture. The weights need not sum to one. -/
noncomputable def mix (w : ι → ℝ) (p : ι → α → ℝ) (x : α) : ℝ :=
  ∑ i, w i * p i x

theorem ent_scale (r : ℝ) (p : α → ℝ) :
    ent (fun x => r * p x) = (∑ x, p x) * negMulLog r + r * ent p := by
  simp only [ent, negMulLog_mul, sum_add_distrib, ← sum_mul, ← mul_sum]

/-- The contribution of one conditioning event to conditional entropy. -/
noncomputable def massEnt (p : α → ℝ) : ℝ :=
  ent p - negMulLog (∑ x, p x)

theorem massEnt_scale (r : ℝ) (p : α → ℝ) :
    massEnt (fun x => r * p x) = r * massEnt p := by
  rw [massEnt, ent_scale, ← mul_sum, negMulLog_mul, massEnt]
  ring

private theorem zero_of_sum_zero {p : α → ℝ} (hp : ∀ x, 0 ≤ p x)
    (h : ∑ x, p x = 0) (x : α) : p x = 0 :=
  (sum_eq_zero_iff_of_nonneg (fun y _ => hp y)).mp h x (mem_univ _)

theorem massEnt_eq {p : α → ℝ} (hp : ∀ x, 0 ≤ p x) :
    massEnt p = ∑ x, (∑ y, p y) * negMulLog (p x / ∑ y, p y) := by
  by_cases h : ∑ x, p x = 0
  · simp [massEnt, ent, zero_of_sum_zero hp h]
  let m := ∑ x, p x
  have hm : m ≠ 0 := h
  have hnorm : ∑ x, p x / m = 1 := by
    simp_rw [div_eq_mul_inv]
    rw [← sum_mul]
    exact mul_inv_cancel₀ hm
  have he := ent_scale m (fun x => p x / m)
  rw [hnorm, one_mul, show (fun x => m * (p x / m)) = p by
    funext x
    exact mul_div_cancel₀ _ hm] at he
  rw [massEnt, he, ← mul_sum, add_sub_cancel_left]
  rfl

/-- The weighted form of Jensen used on each coordinate of a fiber. -/
theorem negMulLog_ratio_sum {a b : ι → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hz : ∀ i, a i = 0 → b i = 0) :
    ∑ i, a i * negMulLog (b i / a i) ≤
      (∑ i, a i) * negMulLog ((∑ i, b i) / ∑ i, a i) := by
  have ha0 : 0 ≤ ∑ i, a i := sum_nonneg fun i _ => ha i
  rcases ha0.eq_or_lt with h | h
  · simp [zero_of_sum_zero ha h.symm]
  have hm : ∑ i, a i * (b i / a i) = ∑ i, b i := by
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : a i = 0
    · simp [hi, hz i hi]
    exact mul_div_cancel₀ _ hi
  have hj := concaveOn_negMulLog.le_map_centerMass
    (p := fun i => b i / a i) (fun i _ => ha i) h
    (fun i _ => Set.mem_Ici.mpr (div_nonneg (hb i) (ha i)))
  simp only [centerMass, smul_eq_mul, Function.comp_apply, hm, inv_mul_eq_div] at hj
  rw [mul_comm (∑ i, a i)]
  exact (div_le_iff₀ h).mp hj

/-- Pooling several fibers can only increase the conditional entropy sum. -/
theorem sum_massEnt_le {p : ι → α → ℝ} (hp : ∀ i x, 0 ≤ p i x) :
    ∑ i, massEnt (p i) ≤ massEnt (fun x => ∑ i, p i x) := by
  let m (i : ι) := ∑ x, p i x
  have hm (i : ι) : 0 ≤ m i := sum_nonneg fun x _ => hp i x
  have ht : ∑ x, ∑ i, p i x = ∑ i, m i := sum_comm
  calc
    _ = ∑ x, ∑ i, m i * negMulLog (p i x / m i) := by
      rw [sum_comm (f := fun x i => m i * negMulLog (p i x / m i))]
      exact sum_congr rfl fun i _ => massEnt_eq (hp i)
    _ ≤ ∑ x, (∑ i, m i) * negMulLog ((∑ i, p i x) / ∑ i, m i) := by
      refine sum_le_sum fun x _ => ?_
      exact negMulLog_ratio_sum hm (fun i => hp i x) (fun i hi => zero_of_sum_zero (hp i) hi x)
    _ = _ := by
      rw [massEnt_eq (p := fun x => ∑ i, p i x) (fun x => sum_nonneg fun i _ => hp i x)]
      simp_rw [ht]

theorem massEnt_mix {w : ι → ℝ} {p : ι → α → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hp : ∀ i x, 0 ≤ p i x) :
    ∑ i, w i * massEnt (p i) ≤ massEnt (mix w p) := by
  have h := sum_massEnt_le (p := fun i x => w i * p i x)
    (fun i x => mul_nonneg (hw i) (hp i x))
  simp_rw [massEnt_scale] at h
  exact h

end FourRoute
end
