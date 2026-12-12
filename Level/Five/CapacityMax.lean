module

public import Level.Five.CapacityBasic
import Mathlib.Topology.Order.Compact

/-!
# Entropy maximization over a finite channel

A closed box imposes nonnegativity and deletes forbidden edges. The row
constraints cut out a compact subset of this box, with one feasible
point given by any deterministic choice of neighbors.
-/

@[expose] public section
namespace FourRoute
open Finset

variable {α : Type*} [Fintype α]

/-- A maximizing output and a transport attaining it. The input can have
any finite nonnegative mass, including zero. -/
theorem exists_max_ent (R : α → α → Prop) (hR : ∀ x, ∃ y, R x y)
    (p : α → ℝ) (hp : ∀ x, 0 ≤ p x) :
    ∃ (q : α → ℝ) (T : α → α → ℝ), Transport R p q T ∧ EntOptimal R p q := by
  classical
  let bound := fun x y => if R x y then p x else 0
  let box := Set.Icc (0 : α → α → ℝ) bound
  let rows := {T : α → α → ℝ | ∀ x, ∑ y, T x y = p x}
  let out := fun (T : α → α → ℝ) (y : α) => ∑ x, T x y
  have hclosed : IsClosed rows := by
    unfold rows
    rw [Set.ofPred_forall]
    refine isClosed_iInter fun x => isClosed_eq ?_ continuous_const
    exact continuous_finsetSum _ fun y _ => (continuous_apply y).comp (continuous_apply x)
  have hc : IsCompact (box ∩ rows) := isCompact_Icc.inter_right hclosed
  have hne : (box ∩ rows).Nonempty := by
    choose f hf using hR
    refine ⟨fun x y => if f x = y then p x else 0, ⟨?_, ?_⟩, ?_⟩
    · intro x y
      change (0 : ℝ) ≤ if f x = y then p x else 0
      split <;> first | exact hp x | exact le_rfl
    · intro x y
      change (if f x = y then p x else 0) ≤ if R x y then p x else 0
      by_cases he : f x = y
      · subst y
        simp [hf x]
      · simp only [ite_eq_right he]
        split <;> first | exact hp x | exact le_rfl
    · intro x
      simp
  have hcont : Continuous out := by
    refine continuous_pi fun y => ?_
    exact continuous_finsetSum _ fun x _ => (continuous_apply y).comp (continuous_apply x)
  obtain ⟨T, ⟨⟨hlo, hhi⟩, hr⟩, hmax⟩ :=
    hc.exists_isMaxOn hne (continuous_ent.comp hcont).continuousOn
  refine ⟨out T, T, ⟨hlo, hr, fun _ => rfl, ?_⟩, ?_⟩
  · intro x y hxy
    have hu : T x y ≤ bound x y := hhi x y
    rw [show bound x y = 0 from ite_eq_right hxy] at hu
    exact hu.antisymm (hlo x y)
  · intro q' T' ht
    have hm : T' ∈ box ∩ rows := by
      refine ⟨⟨ht.nonneg, ?_⟩, ht.row⟩
      intro x y
      change T' x y ≤ if R x y then p x else 0
      split
      · exact ht.le_row x y
      · exact (ht.support x y (by assumption)).le
    have he : q' = out T' := funext fun y => (ht.col y).symm
    rw [he]
    exact hmax hm

end FourRoute
end
