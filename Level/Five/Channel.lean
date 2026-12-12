module

public import Level.Five.ChannelCapacity

/-!
# Finite additive channels

The imported entropy comparison uses a single independent noise law
on an entire joint transition. The remaining bounds here cover a
fixed set of translations and independent noise on finite groups.
-/

@[expose] public section

namespace FourRoute
open Finset Real

variable {α β : Type*} [Fintype α] [Fintype β]

theorem massEnt_nonneg {p : α → ℝ} (hp : ∀ x, 0 ≤ p x) : 0 ≤ massEnt p := by
  have ht : 0 ≤ ∑ x, p x := sum_nonneg fun x _ => hp x
  rw [massEnt_eq hp]
  refine sum_nonneg fun x _ => mul_nonneg ht (negMulLog_nonneg (div_nonneg (hp x) ht) ?_)
  exact div_le_one_of_le₀ (single_le_sum (fun i _ => hp i) (mem_univ x)) ht

/-- Entropy gain is bounded by the expected row entropy. -/
theorem channel_gain_le {K : α → β → ℝ} (hk : ∀ x y, 0 ≤ K x y)
    (hs : ∀ x, ∑ y, K x y = 1) {p : α → ℝ} (hp : ∀ x, 0 ≤ p x) :
    ent (channelOutput K p) - ent p ≤ ∑ x, p x * ent (K x) := by
  rw [channel_gain_eq hs]
  exact sub_le_self _ (sum_nonneg fun y _ =>
    massEnt_nonneg (fun x => mul_nonneg (hp x) (hk x y)))

theorem ent_reindex (e : β ≃ α) (p : α → ℝ) : ent (p ∘ e) = ent p :=
  Equiv.sum_comp e (fun x => negMulLog (p x))

/-- Separate relabelings of input and output are allowed. -/
theorem Transport.reindex {R : α → α → Prop} {S : β → β → Prop}
    {p q : α → ℝ} {A : α → α → ℝ} (h : Transport R p q A)
    (e f : β ≃ α) (hm : ∀ x y, R (e x) (f y) → S x y) :
    Transport S (p ∘ e) (q ∘ f) (fun x y => A (e x) (f y)) := by
  refine ⟨fun _ _ => h.nonneg _ _, ?_, ?_, ?_⟩
  · intro x
    exact (Equiv.sum_comp f (A (e x))).trans (h.row _)
  · intro y
    exact (Equiv.sum_comp e (fun x => A x (f y))).trans (h.col _)
  · intro x y hxy
    exact h.support _ _ (fun h' => hxy (hm x y h'))

variable [AddCommGroup α] {T : Finset α} {p w : α → ℝ}

theorem ent_convolve_le_add (hp : ∀ x, 0 ≤ p x) (hsp : ∑ x, p x = 1)
    (hw : ∀ z, 0 ≤ w z) (hsw : ∑ z, w z = 1) :
    ent (convolve p w) ≤ ent p + ent w := by
  have hsum (x : α) : ∑ y, w (y - x) = 1 := (Equiv.sum_comp (Equiv.subRight x) w).trans hsw
  have h := channel_gain_le (K := fun x y => w (y - x)) (fun _ _ => hw _) hsum hp
  rw [channelOutput_noise] at h
  simp_rw [ent_shift] at h
  rw [← sum_mul, hsp, one_mul] at h
  linarith only [h]

theorem capacity_nonneg (hT : T.Nonempty) (hp : ∀ x, 0 ≤ p x) :
    0 ≤ capacity T p := by
  classical
  obtain ⟨z, hz⟩ := hT
  have h : Transport (fun x y => y - x ∈ T) p (fun y => p (y - z))
      (fun x y => if y - z = x then p x else 0) := by
    constructor
    · intro x y
      split
      · exact hp x
      · exact le_rfl
    · intro x
      rw [← Equiv.sum_comp (Equiv.addRight z)]
      simp
    · intro y
      simp
    · intro x y hxy
      refine ite_eq_right (fun he => hxy ?_)
      rwa [← he, sub_sub_cancel]
  have hc := ent_sub_le_capacity ⟨z, hz⟩ h
  rwa [ent_shift, sub_self] at hc

private theorem row_bound (hT : T.Nonempty) (x : α) (hp : ∀ y, 0 ≤ p y)
    (hs : ∑ y, p y = 1) (hr : ∀ y, y - x ∉ T → p y = 0) :
    ent p ≤ log (#T : ℝ) := by
  classical
  have ht : (0 : ℝ) < #T := by exact_mod_cast card_pos.mpr hT
  let r := fun z => if z ∈ T then (#T : ℝ)⁻¹ else 0
  have hsum : ∑ z, r z = 1 := by
    unfold r
    rw [← sum_filter, show univ.filter (fun z => z ∈ T) = T by ext z; simp,
      sum_const, nsmul_eq_mul,
      mul_inv_cancel₀ ht.ne']
  have hnn (y : α) : 0 ≤ r (y - x) := by
    unfold r
    split <;> positivity
  have hle : ∑ y, r (y - x) ≤ 1 :=
    ((Equiv.sum_comp (Equiv.subRight x) r).trans hsum).le
  have hpos (y : α) (hy : 0 < p y) : 0 < r (y - x) := by
    have hm : y - x ∈ T := Classical.byContradiction fun hn => hy.ne' (hr y hn)
    unfold r
    rw [ite_eq_left hm]
    positivity
  calc
    _ ≤ ∑ y, -p y * log (r (y - x)) := ent_le_cross hp hs hnn hle hpos
    _ = ∑ y, p y * log (#T : ℝ) := by
      refine sum_congr rfl fun y _ => ?_
      by_cases hm : y - x ∈ T
      · simp [r, hm]
      · simp [hr y hm]
    _ = _ := by rw [← sum_mul, hs, one_mul]

/-- Each input has at most #T permissible outputs. -/
theorem capacity_le_log_card (hT : T.Nonempty) (hp : ∀ x, 0 ≤ p x)
    (hs : ∑ x, p x = 1) : capacity T p ≤ log (#T : ℝ) := by
  obtain ⟨q, A, h, _, he⟩ := exists_capacity hT hp
  obtain ⟨K, hk, hsum, hr, ho⟩ := h.exists_kernel (translation_neighbor hT)
  rw [he, ← ho]
  refine (channel_gain_le hk hsum hp).trans ?_
  calc
    _ ≤ ∑ x, p x * log (#T : ℝ) := by
      refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hp x)
      exact row_bound hT x (hk x) (hsum x) (hr x)
    _ = _ := by rw [← sum_mul, hs, one_mul]

/-- Transporting all admissible moves through fixed changes of coordinates
gives a lower bound on the capacity in the new coordinates. -/
theorem capacity_reindex_le [AddCommGroup β] {U : Finset β} (hT : T.Nonempty)
    (hU : U.Nonempty) (hp : ∀ x, 0 ≤ p x) (e f : β ≃ α)
    (hm : ∀ x y, f y - e x ∈ T → y - x ∈ U) :
    capacity T p ≤ capacity U (p ∘ e) := by
  obtain ⟨q, A, h, _, he⟩ := exists_capacity hT hp
  have hc := ent_sub_le_capacity hU (h.reindex e f hm)
  rw [ent_reindex, ent_reindex] at hc
  exact he.trans_le hc

end FourRoute
end
