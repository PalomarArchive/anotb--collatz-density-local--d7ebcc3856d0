module

public import Level.Five.ChannelMass

/-!
# Convexity of entropy gain for a fixed finite channel

Expanding the joint entropy in both orders expresses the gain as the
mean row entropy minus the conditional entropy of the input given the
output. The first quantity is linear in the input law, and the second
one is concave by pooling the columns.
-/

@[expose] public section

namespace FourRoute
open Finset Real

variable {α β ι : Type*} [Fintype α] [Fintype β] [Fintype ι]

/-- Output under a transition matrix, with the input indexed by rows. -/
noncomputable def channelOutput (K : α → β → ℝ) (p : α → ℝ) (y : β) : ℝ :=
  ∑ x, p x * K x y

/-- Chain rule, in a form that allows zero rows in the joint law. -/
theorem channel_gain_eq {K : α → β → ℝ} (hs : ∀ x, ∑ y, K x y = 1) (p : α → ℝ) :
    ent (channelOutput K p) - ent p =
      (∑ x, p x * ent (K x)) - ∑ y, massEnt (fun x => p x * K x y) := by
  have hjoint : ∑ y, ent (fun x => p x * K x y) = ent p + ∑ x, p x * ent (K x) := by
    unfold ent
    rw [sum_comm, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    have h := ent_scale (p x) (K x)
    rw [hs, one_mul] at h
    exact h
  simp only [massEnt, sum_sub_distrib, hjoint]
  change ent (channelOutput K p) - ent p = _ - (_ - ent (channelOutput K p))
  ring

private theorem mixed_row_sum (w : ι → ℝ) (p : ι → α → ℝ) (f : α → ℝ) :
    ∑ x, mix w p x * f x = ∑ i, w i * ∑ x, p i x * f x := by
  simp only [mix, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]

private theorem mixed_columns {w : ι → ℝ} {p : ι → α → ℝ}
    {K : α → β → ℝ} (hw : ∀ i, 0 ≤ w i) (hp : ∀ i x, 0 ≤ p i x)
    (hK : ∀ x y, 0 ≤ K x y) :
    ∑ i, w i * ∑ y, massEnt (fun x => p i x * K x y) ≤
      ∑ y, massEnt (fun x => mix w p x * K x y) := by
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun y _ => ?_
  have h := massEnt_mix (p := fun i x => p i x * K x y)
    hw (fun i x => mul_nonneg (hp i x) (hK x y))
  have hm : mix w (fun i x => p i x * K x y) = fun x => mix w p x * K x y := by
    funext x
    simp only [mix, sum_mul, mul_assoc]
  rw [hm] at h
  exact h

/-- Data processing for the label of a mixture. The channel is common
to all labels. No normalization of the mixture weights is needed. -/
theorem channel_gain_mix {K : α → β → ℝ}
    (hK : ∀ x y, 0 ≤ K x y) (hs : ∀ x, ∑ y, K x y = 1)
    {w : ι → ℝ} {p : ι → α → ℝ} (hw : ∀ i, 0 ≤ w i) (hp : ∀ i x, 0 ≤ p i x) :
    ent (channelOutput K (mix w p)) - ent (mix w p) ≤
      ∑ i, w i * (ent (channelOutput K (p i)) - ent (p i)) := by
  simp_rw [channel_gain_eq hs, mul_sub, sum_sub_distrib]
  rw [mixed_row_sum w p (fun x => ent (K x))]
  exact sub_le_sub_left (mixed_columns hw hp hK) _

end FourRoute
end
