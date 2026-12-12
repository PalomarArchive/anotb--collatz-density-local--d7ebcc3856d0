module

public import Level.Five.IntervalBounds
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement

/-!
# Generating steps

A full cycle for a generator visits distinct points. In a residue ring
every unit gives such a step by cancellation, also in the trivial ring.
-/

@[expose] public section

namespace FourRoute
open Finset Real

variable {α : Type*} [Fintype α] [AddCommGroup α] {M : ℕ}

theorem interval_generator_inj {B : α} (hB : addOrderOf B = Fintype.card α) :
    Set.InjOn (fun i : ℕ => i • B) ↑(range (Fintype.card α)) := by
  intro i hi j hj hij
  refine nsmul_injOn_Iio_addOrderOf ?_ ?_ hij
  · rw [hB]
    exact mem_range.mp hi
  · rw [hB]
    exact mem_range.mp hj

theorem ent_convolve_interval_generator {p : α → ℝ} (hp : ∀ x, 0 ≤ p x)
    (hs : ∑ x, p x = 1) {B : α} (hB : addOrderOf B = Fintype.card α)
    (hM : 2 ^ 290 * Fintype.card α ≤ M) :
    log (Fintype.card α) - ent (convolve p (interval B M)) ≤ 1 / 10 ^ 11 :=
  ent_convolve_interval_large hp hs (interval_generator_inj hB) Fintype.card_pos hM

theorem interval_unit_inj {n : ℕ} {B : ZMod n} (hB : IsUnit B) :
    Set.InjOn (fun i : ℕ => i • B) ↑(range n) := by
  intro i hi j hj hij
  simp only [nsmul_eq_mul] at hij
  have hv := congrArg ZMod.val (hB.mul_right_cancel hij)
  rwa [ZMod.val_natCast_of_lt (mem_range.mp hi), ZMod.val_natCast_of_lt (mem_range.mp hj)] at hv

theorem ent_convolve_interval_zmod {n : ℕ} [NeZero n] {p : ZMod n → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1) {B : ZMod n} (hB : IsUnit B)
    (hM : 2 ^ 290 * n ≤ M) :
    log n - ent (convolve p (interval B M)) ≤ 1 / 10 ^ 11 :=
  ent_convolve_interval_large hp hs (interval_unit_inj hB) (NeZero.pos n) hM

end FourRoute
end
