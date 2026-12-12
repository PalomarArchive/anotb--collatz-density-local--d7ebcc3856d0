module

public import Level.Five.ChannelDPI

/-!
# Entropy gain of a mixture with a common move relation

Recover one transition matrix from a joint law on the mixture.
On null input rows choose any admissible edge. The resulting matrix
acts on every component and gives an admissible output for each.
-/

@[expose] public section

namespace FourRoute
open Finset Real

variable {α ι : Type*} [Fintype α] [Fintype ι]

theorem Transport.input_nonneg {R : α → α → Prop} {p q : α → ℝ} {A : α → α → ℝ}
    (h : Transport R p q A) (x : α) : 0 ≤ p x := by
  rw [← h.row x]
  exact sum_nonneg fun y _ => h.nonneg x y

/-- A supported transition matrix exists even at inputs of zero mass. -/
theorem Transport.exists_kernel {R : α → α → Prop} {p q : α → ℝ} {A : α → α → ℝ}
    (h : Transport R p q A) (hR : ∀ x, ∃ y, R x y) :
    ∃ K : α → α → ℝ, (∀ x y, 0 ≤ K x y) ∧ (∀ x, ∑ y, K x y = 1) ∧
      (∀ x y, ¬ R x y → K x y = 0) ∧ channelOutput K p = q := by
  classical
  choose f hf using hR
  let K (x y : α) : ℝ :=
    if p x = 0 then (if f x = y then 1 else 0) else A x y / p x
  have hmul (x y : α) : p x * K x y = A x y := by
    by_cases hx : p x = 0
    · have hz := (h.le_row x y).trans_eq hx
      rw [hx, zero_mul]
      exact le_antisymm (h.nonneg x y) hz
    unfold K
    rw [ite_eq_right hx, mul_div_cancel₀ _ hx]
  refine ⟨K, ?_, ?_, ?_, ?_⟩
  · intro x y
    unfold K
    split
    · split <;> norm_num
    exact div_nonneg (h.nonneg x y) (h.input_nonneg x)
  · intro x
    by_cases hx : p x = 0
    · simp [K, hx]
    apply mul_left_cancel₀ hx
    rw [mul_sum, mul_one]
    exact (sum_congr rfl fun y _ => hmul x y).trans (h.row x)
  · intro x y hxy
    have hn : f x ≠ y := fun he => hxy (he ▸ hf x)
    simp [K, hn, h.support x y hxy]
  · funext y
    exact (sum_congr rfl fun x _ => hmul x y).trans (h.col y)

theorem transport_channelOutput {R : α → α → Prop} {K : α → α → ℝ}
    (hk : ∀ x y, 0 ≤ K x y) (hs : ∀ x, ∑ y, K x y = 1)
    (hr : ∀ x y, ¬ R x y → K x y = 0) {p : α → ℝ} (hp : ∀ x, 0 ≤ p x) :
    Transport R p (channelOutput K p) (fun x y => p x * K x y) := by
  refine ⟨fun x y => mul_nonneg (hp x) (hk x y), ?_, fun _ => rfl, ?_⟩
  · intro x
    rw [← mul_sum, hs, mul_one]
  · intro x y hxy
    rw [hr x y hxy, mul_zero]

/-- A separate upper bound on each component's optimal gain
bounds the gain of every admissible transport on the mixture. -/
theorem transport_gain_mix {R : α → α → Prop} (hR : ∀ x, ∃ y, R x y)
    {w : ι → ℝ} {p : ι → α → ℝ} (hw : ∀ i, 0 ≤ w i) (hp : ∀ i x, 0 ≤ p i x)
    {c : ι → ℝ} (hc : ∀ i q A, Transport R (p i) q A → ent q - ent (p i) ≤ c i)
    {q : α → ℝ} {A : α → α → ℝ} (h : Transport R (mix w p) q A) :
    ent q - ent (mix w p) ≤ ∑ i, w i * c i := by
  obtain ⟨K, hk, hs, hr, ho⟩ := h.exists_kernel hR
  rw [← ho]
  refine (channel_gain_mix hk hs hw hp).trans (sum_le_sum fun i _ => ?_)
  exact mul_le_mul_of_nonneg_left (hc i _ _ (transport_channelOutput hk hs hr (hp i))) (hw i)

end FourRoute
end
