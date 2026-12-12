module

public import Level.Five.ChannelDPI

/-!
# Independent additive noise on a finite abelian group

The noise is sampled independently of the entire transition. Mixing
simultaneous translations of its two endpoints preserves every
permitted difference, including when a group element has zero mass.
-/

@[expose] public section

namespace FourRoute
open Finset Real

variable {α ι : Type*} [Fintype α] [Fintype ι]

/-- The entropy of a mixture dominates the mean entropy. -/
theorem ent_mix_ge {w : ι → ℝ} {p : ι → α → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (hp : ∀ i x, 0 ≤ p i x) :
    ∑ i, w i * ent (p i) ≤ ent (mix w p) := by
  simp only [ent, mix, mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun x _ => ?_
  have h := concaveOn_negMulLog.le_map_sum
    (p := fun i => p i x) (fun i _ => hw i) hs (fun i _ => Set.mem_Ici.mpr (hp i x))
  simpa only [smul_eq_mul] using h

theorem transport_mix {R : α → α → Prop} {p q : ι → α → ℝ} {A : ι → α → α → ℝ}
    {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (h : ∀ i, Transport R (p i) (q i) (A i)) :
    Transport R (mix w p) (mix w q) (fun x y => ∑ i, w i * A i x y) := by
  refine ⟨fun x y => sum_nonneg fun i _ => mul_nonneg (hw i) ((h i).nonneg x y), ?_, ?_, ?_⟩
  · intro x
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [← mul_sum, (h i).row]
  · intro y
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [← mul_sum, (h i).col]
  · intro x y hxy
    exact sum_eq_zero fun i _ => by rw [(h i).support x y hxy, mul_zero]

variable [AddCommGroup α]

/-- The law of an independent sum. -/
noncomputable def convolve (p w : α → ℝ) (y : α) : ℝ :=
  ∑ z, w z * p (y - z)

theorem convolve_eq_mix (p w : α → ℝ) :
    convolve p w = mix w (fun z y => p (y - z)) := rfl

theorem convolve_nonneg {p w : α → ℝ} (hp : ∀ x, 0 ≤ p x)
    (hw : ∀ z, 0 ≤ w z) (y : α) : 0 ≤ convolve p w y :=
  sum_nonneg fun z _ => mul_nonneg (hw z) (hp _)

theorem sum_convolve (p w : α → ℝ) :
    ∑ y, convolve p w y = (∑ z, w z) * ∑ x, p x := by
  unfold convolve
  rw [sum_comm, sum_mul]
  refine sum_congr rfl fun z _ => ?_
  rw [← mul_sum]
  exact congrArg (w z * ·) (Equiv.sum_comp (Equiv.subRight z) p)

theorem ent_shift (p : α → ℝ) (z : α) :
    ent (fun x => p (x - z)) = ent p :=
  Equiv.sum_comp (Equiv.subRight z) (fun x => negMulLog (p x))

theorem ent_convolve_ge {p w : α → ℝ} (hp : ∀ x, 0 ≤ p x)
    (hw : ∀ z, 0 ≤ w z) (hs : ∑ z, w z = 1) : ent p ≤ ent (convolve p w) := by
  have h := ent_mix_ge (p := fun z x => p (x - z)) hw hs (fun _ _ => hp _)
  simp_rw [ent_shift] at h
  rw [← sum_mul, hs, one_mul] at h
  exact h

variable {T : Finset α} {p q w : α → ℝ} {A : α → α → ℝ}

/-- Simultaneous translation preserves a transport supported on differences. -/
theorem Transport.shift (h : Transport (fun x y => y - x ∈ T) p q A) (z : α) :
    Transport (fun x y => y - x ∈ T) (fun x => p (x - z)) (fun y => q (y - z))
      (fun x y => A (x - z) (y - z)) := by
  refine ⟨fun x y => h.nonneg _ _, ?_, ?_, ?_⟩
  · intro x
    exact (Equiv.sum_comp (Equiv.subRight z) (A (x - z))).trans (h.row _)
  · intro y
    exact (Equiv.sum_comp (Equiv.subRight z) (fun x => A x (y - z))).trans (h.col _)
  · intro x y hxy
    exact h.support _ _ (by simpa only [sub_sub_sub_cancel_right] using hxy)

/-- The same independent noise is added to both endpoints of a transition. -/
theorem Transport.convolve (h : Transport (fun x y => y - x ∈ T) p q A)
    (hw : ∀ z, 0 ≤ w z) :
    Transport (fun x y => y - x ∈ T) (FourRoute.convolve p w) (FourRoute.convolve q w)
      (fun x y => ∑ z, w z * A (x - z) (y - z)) :=
  transport_mix (p := fun z x => p (x - z)) (q := fun z y => q (y - z))
    (A := fun z x y => A (x - z) (y - z)) hw h.shift

/-- Convolution is the channel with transition probabilities w(y-x). -/
theorem channelOutput_noise (p w : α → ℝ) :
    channelOutput (fun x y => w (y - x)) p = convolve p w := by
  funext y
  unfold channelOutput convolve
  refine Fintype.sum_equiv (Equiv.subLeft y) _ _ fun x => ?_
  change p x * w (y - x) = w (y - x) * p (y - (y - x))
  rw [sub_sub_cancel, mul_comm]

/-- Revealing a mixture label can only increase the entropy gain
from the same independent noise, averaged over the labels. -/
theorem convolve_gain_mix (hw : ∀ z, 0 ≤ w z) (hs : ∑ z, w z = 1)
    {v : ι → ℝ} {r : ι → α → ℝ} (hv : ∀ i, 0 ≤ v i) (hr : ∀ i x, 0 ≤ r i x) :
    ent (convolve (mix v r) w) - ent (mix v r) ≤
      ∑ i, v i * (ent (convolve (r i) w) - ent (r i)) := by
  have hsum (x : α) : ∑ y, w (y - x) = 1 := (Equiv.sum_comp (Equiv.subRight x) w).trans hs
  have h := channel_gain_mix (K := fun x y => w (y - x)) (fun _ _ => hw _) hsum hv hr
  simp_rw [channelOutput_noise] at h
  exact h

end FourRoute
end
