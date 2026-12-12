module

public import Level.Five.ChannelKernel
public import Level.Five.ChannelNoise
public import Level.Five.CapacityMax

/-!
# Capacity of a finite set of translations

Capacity is the largest entropy gain over all supported joint laws.
It is convex in the input law, invariant under translation and
nonincreasing under independent convolution.
-/

@[expose] public section

namespace FourRoute
open Finset Real

variable {α ι : Type*} [Fintype α] [AddCommGroup α] [Fintype ι]

/-- Maximum entropy gain from moves supported on the given translations. -/
noncomputable def capacity (T : Finset α) (p : α → ℝ) : ℝ :=
  sSup {c : ℝ | ∃ (q : α → ℝ) (A : α → α → ℝ),
    Transport (fun x y => y - x ∈ T) p q A ∧ c = ent q - ent p}

variable {T : Finset α} {p q w : α → ℝ} {A : α → α → ℝ}

theorem capacity_eq (h : Transport (fun x y => y - x ∈ T) p q A)
    (ho : EntOptimal (fun x y => y - x ∈ T) p q) :
    capacity T p = ent q - ent p := by
  unfold capacity
  apply IsGreatest.csSup_eq
  refine ⟨⟨q, A, h, rfl⟩, ?_⟩
  rintro c ⟨r, B, hr, rfl⟩
  exact sub_le_sub (ho r B hr) le_rfl

omit [Fintype α] in
theorem translation_neighbor (hT : T.Nonempty) (x : α) : ∃ y, y - x ∈ T := by
  obtain ⟨z, hz⟩ := hT
  exact ⟨z + x, by rwa [add_sub_cancel_right]⟩

theorem exists_capacity (hT : T.Nonempty) (hp : ∀ x, 0 ≤ p x) :
    ∃ q A, Transport (fun x y => y - x ∈ T) p q A ∧
      EntOptimal (fun x y => y - x ∈ T) p q ∧ capacity T p = ent q - ent p := by
  obtain ⟨r, B, h, ho⟩ := exists_max_ent _ (translation_neighbor hT) p hp
  exact ⟨r, B, h, ho, capacity_eq h ho⟩

theorem ent_sub_le_capacity (hT : T.Nonempty)
    (h : Transport (fun x y => y - x ∈ T) p q A) :
    ent q - ent p ≤ capacity T p := by
  obtain ⟨_, _, _, ho, he⟩ := exists_capacity hT h.input_nonneg
  rw [he]
  exact sub_le_sub (ho q A h) le_rfl

/-- Convexity for arbitrary finite nonnegative mixtures. -/
theorem capacity_mix_le (hT : T.Nonempty) {v : ι → ℝ} {r : ι → α → ℝ}
    (hv : ∀ i, 0 ≤ v i) (hr : ∀ i x, 0 ≤ r i x) :
    capacity T (mix v r) ≤ ∑ i, v i * capacity T (r i) := by
  have hm (x : α) : 0 ≤ mix v r x :=
    sum_nonneg fun i _ => mul_nonneg (hv i) (hr i x)
  obtain ⟨_, _, h, _, he⟩ := exists_capacity hT hm
  rw [he]
  exact transport_gain_mix (translation_neighbor hT) hv hr
    (fun _ _ _ h' => ent_sub_le_capacity hT h') h

theorem capacity_shift (T : Finset α) (p : α → ℝ) (z : α) :
    capacity T (fun x => p (x - z)) = capacity T p := by
  unfold capacity
  congr 1
  ext c
  constructor
  · rintro ⟨r, B, h, hc⟩
    have hs := h.shift (-z)
    have hi : (fun x => p ((x - (-z)) - z)) = p := by
      funext x
      rw [sub_neg_eq_add, add_sub_cancel_right]
    rw [hi] at hs
    refine ⟨_, _, hs, ?_⟩
    rw [ent_shift]
    rwa [ent_shift] at hc
  · rintro ⟨r, B, h, hc⟩
    refine ⟨_, _, h.shift z, ?_⟩
    rwa [ent_shift, ent_shift]

/-- Adding independent noise cannot increase the optimal gain. -/
theorem capacity_convolve_le (hT : T.Nonempty) (hp : ∀ x, 0 ≤ p x)
    (hw : ∀ z, 0 ≤ w z) (hs : ∑ z, w z = 1) :
    capacity T (convolve p w) ≤ capacity T p := by
  rw [convolve_eq_mix]
  refine (capacity_mix_le hT (r := fun z x => p (x - z)) hw (fun _ _ => hp _)).trans_eq ?_
  simp_rw [capacity_shift]
  rw [← sum_mul, hs, one_mul]

/-- Bound the gain even when a move is chosen after seeing the noisy input. -/
theorem noisy_transport_le (hT : T.Nonempty) (hp : ∀ x, 0 ≤ p x)
    (hw : ∀ z, 0 ≤ w z) (hs : ∑ z, w z = 1)
    (h : Transport (fun x y => y - x ∈ T) (convolve p w) q A) :
    ent q ≤ ent (convolve p w) + capacity T p := by
  have hg := (ent_sub_le_capacity hT h).trans (capacity_convolve_le hT hp hw hs)
  linarith only [hg]

/-- Entropy comparison (7) for an optimal transition. The noise added
to both endpoints is independent of their joint law. -/
theorem ent_convolve_sub_le (hT : T.Nonempty)
    (h : Transport (fun x y => y - x ∈ T) p q A)
    (ho : EntOptimal (fun x y => y - x ∈ T) p q)
    (hw : ∀ z, 0 ≤ w z) (hs : ∑ z, w z = 1) :
    ent (convolve q w) - ent q ≤ ent (convolve p w) - ent p := by
  have hg := noisy_transport_le hT h.input_nonneg hw hs (h.convolve hw)
  rw [capacity_eq h ho] at hg
  linarith only [hg]

end FourRoute
end
