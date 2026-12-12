module

public import Level.Five.IntervalImage
import Mathlib.Algebra.BigOperators.Fin

/-!
# Entropy cost of adding a short independent interval

Before projection the two indices sum in a set of size at most M+R.
Revealing the second index leaves a translated interval of size M.
Use the common channel that multiplies the index by B and adds the
independent input. Data processing bounds the final entropy increment
by the logarithm of the ratio of the two sizes.
-/

@[expose] public section

namespace FourRoute
open Finset Real

theorem channelOutput_mix {α β ι : Type*} [Fintype α] [Fintype ι]
    (K : α → β → ℝ) (v : ι → ℝ) (p : ι → α → ℝ) :
    channelOutput K (mix v p) = mix v (fun i => channelOutput K (p i)) := by
  funext y
  simp only [channelOutput, mix, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]

theorem sum_mix {α ι : Type*} [Fintype α] [Fintype ι]
    (v : ι → ℝ) (p : ι → α → ℝ) :
    ∑ x, mix v p x = ∑ i, v i * ∑ x, p i x := by
  simp only [mix, mul_sum]
  rw [sum_comm]

variable {α : Type*} [Fintype α] [AddCommGroup α]
variable {M R : ℕ}

/-- The value outside range M is immaterial to the law. -/
private def addIndex (M : ℕ) (z : Fin R) (i : ℕ) : Fin (M + R) :=
  ⟨min i M + z.val, by have := min_le_right i M; omega⟩

private theorem addIndex_val (z : Fin R) {i : ℕ} (hi : i ∈ range M) :
    (addIndex M z i).val = i + z.val := by
  simp only [addIndex, min_eq_left (mem_range.mp hi).le]

private theorem addIndex_inj (M : ℕ) (z : Fin R) :
    Set.InjOn (addIndex M z) ↑(range M) := by
  intro i hi j hj h
  have hv := congrArg Fin.val h
  rw [addIndex_val z hi, addIndex_val z hj] at hv
  exact Nat.add_right_cancel hv

private theorem interval_branch (p : α → ℝ) (B : α) (M : ℕ) (z : Fin R) :
    channelOutput (fun (i : Fin (M + R)) y => p (y - i.val • B))
      (rangeLaw (addIndex M z) M) =
        fun y => convolve p (interval B M) (y - z.val • B) := by
  funext y
  rw [channelOutput, rangeLaw_expectation, convolve_interval]
  refine congrArg ((M : ℝ)⁻¹ * ·) (sum_congr rfl fun i hi => ?_)
  rw [addIndex_val z hi, add_nsmul, sub_sub, add_comm (z.val • B)]

private theorem interval_mixture (p : α → ℝ) (B : α) (R : ℕ) :
    mix (fun _ : Fin R => (R : ℝ)⁻¹) (fun z y => p (y - z.val • B)) =
      convolve p (interval B R) := by
  funext y
  rw [mix, ← mul_sum, convolve_interval]
  exact congrArg ((R : ℝ)⁻¹ * ·)
    (Fin.sum_univ_eq_sum_range (fun i => p (y - i • B)) R)

/-- The bound is independent of the size of the group and requires no
restriction on wraparound or on the step B. -/
theorem ent_convolve_interval_add_le {p : α → ℝ} (hp : ∀ x, 0 ≤ p x)
    (hs : ∑ x, p x = 1) (B : α) (hM : 0 < M) (hR : 0 < R) :
    ent (convolve (convolve p (interval B M)) (interval B R)) -
      ent (convolve p (interval B M)) ≤ log (((M : ℝ) + R) / M) := by
  let v := fun _ : Fin R => (R : ℝ)⁻¹
  let r := fun z : Fin R => rangeLaw (addIndex M z) M
  let K := fun (i : Fin (M + R)) (y : α) => p (y - i.val • B)
  have hv (z : Fin R) : 0 ≤ v z := by unfold v; positivity
  have hv1 : ∑ z, v z = 1 := by
    unfold v
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ (by positivity)]
  have hr (z : Fin R) (x : Fin (M + R)) : 0 ≤ r z x := rangeLaw_nonneg _ _ _
  have hr1 (z : Fin R) : ∑ x, r z x = 1 := sum_rangeLaw _ hM
  have hmix (x : Fin (M + R)) : 0 ≤ mix v r x :=
    sum_nonneg fun z _ => mul_nonneg (hv z) (hr z x)
  have hmix1 : ∑ x, mix v r x = 1 := by
    rw [sum_mix]
    simp_rw [hr1, mul_one]
    exact hv1
  have hrow (i : Fin (M + R)) : ∑ y, K i y = 1 :=
    (Equiv.sum_comp (Equiv.subRight (i.val • B)) p).trans hs
  have hout (z : Fin R) :
      channelOutput K (r z) = fun y => convolve p (interval B M) (y - z.val • B) :=
    interval_branch p B M z
  have he : channelOutput K (mix v r) =
      convolve (convolve p (interval B M)) (interval B R) := by
    rw [channelOutput_mix]
    simp_rw [hout]
    exact interval_mixture _ _ _
  have hg (z : Fin R) : ent (channelOutput K (r z)) - ent (r z) =
      ent (convolve p (interval B M)) - log M := by
    rw [hout, ent_shift, show ent (r z) = log M from ent_rangeLaw hM (addIndex_inj M z)]
  have h := channel_gain_mix (K := K) (fun _ _ => hp _) hrow hv hr
  rw [he] at h
  simp_rw [hg] at h
  rw [← sum_mul, hv1, one_mul] at h
  let _ : NeZero (M + R) := ⟨by omega⟩
  have hl := ent_le_log_card (mix v r) hmix hmix1
  rw [Fintype.card_fin, Nat.cast_add] at hl
  rw [log_div (by positivity) (by positivity)]
  linarith only [hl, h]

theorem ent_convolve_interval_add_le_ratio {p : α → ℝ} (hp : ∀ x, 0 ≤ p x)
    (hs : ∑ x, p x = 1) (B : α) (hM : 0 < M) (hR : 0 < R) :
    ent (convolve (convolve p (interval B M)) (interval B R)) -
      ent (convolve p (interval B M)) ≤ (R : ℝ) / M := by
  refine (ent_convolve_interval_add_le hp hs B hM hR).trans ?_
  refine (log_le_sub_one_of_pos (by positivity)).trans_eq ?_
  rw [add_div, div_self (by positivity)]
  ring

end FourRoute
end
