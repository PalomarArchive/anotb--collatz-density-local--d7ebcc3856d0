module

public import Level.Five.CapacityEdge
public import Level.Five.CapacityLayers

/-!
# Entropy gained by an expanding relation

At a maximizing output, the mass of every used column is the minimum
among the neighbors of the corresponding row. After taking the power
125/113, the normalized minima form a subprobability law. Gibbs'
inequality for this law gives the gain with coefficient 12/125.
-/

@[expose] public section
namespace FourRoute
open Finset Real

variable {α : Type*} [Fintype α] {R : α → α → Prop} {p q : α → ℝ} {T : α → α → ℝ}

/-- Output entropy evaluated under the input law, using the common mass
of the output columns used by each row. -/
theorem Transport.ent_eq_cross (ht : Transport R p q T) {f : α → ℝ}
    (he : ∀ x y, 0 < T x y → f x = q y) :
    ent q = ∑ x, -p x * log (f x) := by
  calc
    ent q = ∑ y, ∑ x, -T x y * log (q y) := by
      unfold ent
      refine sum_congr rfl fun y _ => ?_
      rw [← sum_mul, sum_neg_distrib, ht.col, negMulLog_def]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      rw [← ht.row x, ← sum_neg_distrib, sum_mul]
      refine sum_congr rfl fun y _ => ?_
      rcases (ht.nonneg x y).eq_or_lt with h | h
      · simp [← h]
      · rw [he x y h]

variable [Nonempty α]

private theorem power_cross {f : α → ℝ} (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1)
    (hf : ∀ x, 0 < p x → 0 < f x) :
    ∑ x, -p x * log (((Fintype.card α : ℝ) * f x) ^ (125 / 113 : ℝ) / Fintype.card α) =
      125 / 113 * (∑ x, -p x * log (f x)) - 12 / 113 * log (Fintype.card α) := by
  have hn : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  calc
    _ = ∑ x, (125 / 113 * (-p x * log (f x)) -
        (12 / 113 * log (Fintype.card α)) * p x) := by
      refine sum_congr rfl fun x _ => ?_
      rcases (hp x).eq_or_lt with h | h
      · simp [← h]
      have hx := hf x h
      rw [log_div (by positivity) hn.ne', log_rpow (mul_pos hn hx), log_mul hn.ne' hx.ne']
      ring
    _ = _ := by rw [sum_sub_distrib, ← mul_sum, ← mul_sum, hs, mul_one]

/-- Every entropy-maximizing admissible output recovers at least 12/125
of the input deficit from the uniform law. -/
theorem EntOptimal.gain (ho : EntOptimal R p q) (ht : Transport R p q T)
    (hR : ∀ x, ∃ y, R x y) (he : Expands R) (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1) :
    (12 / 125 : ℝ) * (log (Fintype.card α) - ent p) ≤ ent q - ent p := by
  obtain ⟨f, hf, hpos, hmin, heq⟩ := ho.exists_minimum ht hR
  have hsum := he.power_sum hR hf ht.output_nonneg (ht.output_sum hs) hmin
  have hn : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  have hk := ent_le_cross hp hs (fun x => by have := hf x; positivity) hsum
    (fun x hx => by have := hpos x hx; positivity)
  rw [power_cross hp hs hpos, ← ht.ent_eq_cross heq] at hk
  linarith only [hk]

/-- An expanding move relation admits a randomized transition realizing
the entropy gain. The transition is given by its joint mass matrix. -/
theorem entropy_transport (R : α → α → Prop) (hR : ∀ x, ∃ y, R x y)
    (he : Expands R) (p : α → ℝ) (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1) :
    ∃ (q : α → ℝ) (T : α → α → ℝ), Transport R p q T ∧
      (∀ y, 0 ≤ q y) ∧ (∑ y, q y = 1) ∧
      (12 / 125 : ℝ) * (log (Fintype.card α) - ent p) ≤ ent q - ent p := by
  obtain ⟨q, T, ht, ho⟩ := exists_max_ent R hR p hp
  exact ⟨q, T, ht, ht.output_nonneg, ht.output_sum hs, ho.gain ht hR he hp hs⟩

end FourRoute
end
