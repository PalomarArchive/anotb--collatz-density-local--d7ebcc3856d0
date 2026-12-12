module

public import Level.Five.Capacity
public import Level.Five.ChannelMass
import Mathlib.Data.Fintype.BigOperators

/-!
# Entropy transport with a fixed second coordinate

First homogenize the entropy gain so that empty conditioning events
require no division. Applying this inequality to each column gives a
joint move which preserves the second marginal exactly.
-/

@[expose] public section
namespace FourRoute
open Finset Real

variable {α β : Type*} [Fintype α] [Fintype β] [Nonempty α]

/-- A version of the entropy gain for a row of arbitrary nonnegative mass. -/
theorem entropy_transport_mass (R : α → α → Prop) (hR : ∀ x, ∃ y, R x y)
    (he : Expands R) (p : α → ℝ) (hp : ∀ x, 0 ≤ p x) :
    ∃ (q : α → ℝ) (T : α → α → ℝ), Transport R p q T ∧
      (∑ y, q y = ∑ x, p x) ∧
      (12 / 125 : ℝ) * ((∑ x, p x) * log (Fintype.card α) +
        negMulLog (∑ x, p x) - ent p) ≤ ent q - ent p := by
  let m := ∑ x, p x
  have hm : 0 ≤ m := sum_nonneg fun i _ => hp i
  rcases hm.eq_or_lt with h | h
  · have hpz : p = fun _ => 0 := by
      funext x
      exact (sum_eq_zero_iff_of_nonneg (s := univ) (fun y _ => hp y)).mp h.symm x (mem_univ _)
    rw [hpz]
    refine ⟨fun _ => 0, fun _ _ => 0, ⟨fun _ _ => le_rfl, ?_, ?_, fun _ _ _ => rfl⟩,
      rfl, ?_⟩ <;> simp [ent]
  let p' := fun x => p x / m
  have h₀ : ∀ x, 0 ≤ p' x := fun x => div_nonneg (hp x) hm
  have h₁ : ∑ x, p' x = 1 := by
    unfold p'
    simp_rw [div_eq_mul_inv]
    rw [← sum_mul]
    exact mul_inv_cancel₀ h.ne'
  obtain ⟨q, T, ht, _, hq, hg⟩ := entropy_transport R hR he p' h₀ h₁
  have hp' : (fun x => m * p' x) = p := by
    funext x
    exact mul_div_cancel₀ _ h.ne'
  refine ⟨fun y => m * q y, fun x y => m * T x y, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · exact fun x y => mul_nonneg hm (ht.nonneg x y)
  · intro x
    rw [← mul_sum, ht.row]
    exact congrFun hp' x
  · intro y
    rw [← mul_sum, ht.col]
  · intro x y hxy
    rw [ht.support x y hxy, mul_zero]
  · rw [← mul_sum, hq, mul_one]
  · have ep := ent_scale m p'
    rw [hp', h₁, one_mul] at ep
    rw [ent_scale, hq, one_mul, ep]
    change (12 / 125 : ℝ) * (m * log (Fintype.card α) + negMulLog m -
      (negMulLog m + m * ent p')) ≤ _
    linarith only [mul_le_mul_of_nonneg_left hg hm]

/-- Conditional entropy gain when the first coordinate moves along R and
the second coordinate is unchanged. -/
theorem entropy_transport_joint (R : α → α → Prop) (hR : ∀ x, ∃ y, R x y)
    (he : Expands R) (p : α × β → ℝ) (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1) :
    ∃ (q : α × β → ℝ) (T : α × β → α × β → ℝ),
      Transport (fun x y => x.2 = y.2 ∧ R x.1 y.1) p q T ∧
      (∀ y, 0 ≤ q y) ∧ (∑ y, q y = 1) ∧
      (∀ b, ∑ a, q (a, b) = ∑ a, p (a, b)) ∧
      (12 / 125 : ℝ) * (log (Fintype.card α) + ent (fun b => ∑ a, p (a, b)) - ent p) ≤
        ent q - ent p := by
  classical
  let v := fun b a => p (a, b)
  choose w M ht hsum hg using fun b => entropy_transport_mass R hR he (v b)
    (fun a => hp (a, b))
  let q := fun x : α × β => w x.2 x.1
  let T := fun x y : α × β => if x.2 = y.2 then M x.2 x.1 y.1 else 0
  have hj : Transport (fun x y => x.2 = y.2 ∧ R x.1 y.1) p q T := by
    constructor
    · intro x y
      unfold T
      split
      · exact (ht _).nonneg _ _
      · exact le_rfl
    · rintro ⟨a, b⟩
      rw [Fintype.sum_prod_type]
      simpa [T] using (ht b).row a
    · rintro ⟨a, b⟩
      rw [Fintype.sum_prod_type]
      simpa [T, q] using (ht b).col a
    · intro x y hxy
      unfold T
      split
      · rename_i h
        exact (ht _).support _ _ fun h' => hxy ⟨h, h'⟩
      · rfl
  refine ⟨q, T, hj, hj.output_nonneg, hj.output_sum hs, hsum, ?_⟩
  have hv : ∑ b, ∑ a, v b a = 1 := (Fintype.sum_prod_type_right p).symm.trans hs
  have ev : ∑ b, ent (v b) = ent p := by
    unfold ent
    rw [Fintype.sum_prod_type_right (fun x => negMulLog (p x))]
  have ew : ∑ b, ent (w b) = ent q := by
    unfold ent
    rw [Fintype.sum_prod_type_right (fun x => negMulLog (q x))]
  have h := sum_le_sum (s := univ) fun b _ => hg b
  rw [← mul_sum, sum_sub_distrib, sum_add_distrib, ← sum_mul, hv, one_mul,
    sum_sub_distrib, ev, ew] at h
  exact h

end FourRoute
end
