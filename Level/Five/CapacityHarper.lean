module

public import Level.Five.CapacityJoint
public import Level.Five.HarperData

/-!
# Three-mark entropy transport on the 166-bit interval

The neighborhood theorem counts sets of natural representatives. Mapping
a finite coordinate to its value preserves cardinalities and gives the
set expansion hypothesis for the entropy inequality.
-/

@[expose] public section
namespace FourRoute
open Finset Real

private theorem range_image {n : ℕ} (A : Finset (Fin n)) : A.image Fin.val ⊆ range n := by
  intro x hx
  obtain ⟨a, _, rfl⟩ := mem_image.mp hx
  exact mem_range.mpr a.isLt

/-- Expansion on the finite alphabet used in the conditional transition. -/
theorem Harper166.expands (hh : Harper166) :
    Expands (fun x y : Fin (2 ^ 166) => Hit 166 3 x.val y.val) := by
  intro A B h
  have hN : ∀ x ∈ A.image Fin.val, ∀ y < 2 ^ 166, Hit 166 3 x y → y ∈ B.image Fin.val := by
    intro x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨⟨y, hy⟩, h a ha ⟨y, hy⟩ hxy, rfl⟩
  have hf : Function.Injective (Fin.val : Fin (2 ^ 166) → ℕ) := fun _ _ e => Fin.ext e
  have he := hh (range_image A) (range_image B) hN
  rw [card_image_of_injective _ hf, card_image_of_injective _ hf] at he
  rw [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  exact he

private theorem no_mark_neighbor (x : Fin (2 ^ 166)) :
    ∃ y : Fin (2 ^ 166), Hit 166 3 x.val y.val := by
  refine ⟨x, 0, Nat.zero_le _, 0, ?_, ?_⟩
  · refine ⟨fun _ => 0, ?_, ?_, ?_⟩ <;> simp
  · rw [sub_self, mul_zero]

/-- An output law supported by the allowed moves from the given input. -/
theorem Harper166.entropy_transport (hh : Harper166) (p : Fin (2 ^ 166) → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1) :
    ∃ (q : Fin (2 ^ 166) → ℝ) (T : Fin (2 ^ 166) → Fin (2 ^ 166) → ℝ),
      Transport (fun x y => Hit 166 3 x.val y.val) p q T ∧
      (∀ y, 0 ≤ q y) ∧ (∑ y, q y = 1) ∧
      (12 / 125 : ℝ) * (log (2 ^ 166) - ent p) ≤ ent q - ent p := by
  simpa only [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] using
    FourRoute.entropy_transport _ no_mark_neighbor hh.expands p hp hs

/-- Move only the 166-bit coordinate, preserving the second coordinate and
gaining entropy according to the deficit conditional on that coordinate. -/
theorem Harper166.entropy_transport_joint {β : Type*} [Fintype β] (hh : Harper166)
    (p : Fin (2 ^ 166) × β → ℝ) (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1) :
    ∃ (q : Fin (2 ^ 166) × β → ℝ)
      (T : Fin (2 ^ 166) × β → Fin (2 ^ 166) × β → ℝ),
      Transport (fun x y => x.2 = y.2 ∧ Hit 166 3 x.1.val y.1.val) p q T ∧
      (∀ y, 0 ≤ q y) ∧ (∑ y, q y = 1) ∧
      (∀ b, ∑ a, q (a, b) = ∑ a, p (a, b)) ∧
      (12 / 125 : ℝ) * (log (2 ^ 166) + ent (fun b => ∑ a, p (a, b)) - ent p) ≤
        ent q - ent p := by
  simpa only [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] using
    FourRoute.entropy_transport_joint _ no_mark_neighbor hh.expands p hp hs

end FourRoute
end
