module

public import Level.Route.Fiber
public import Level.Route.Reach

/-! # Forward slices and their complements under a routing link -/

@[expose] public section

namespace Route

open Finset
open scoped Pointwise

private lemma scale_bijective (n : ℕ) :
    Function.Bijective ((2 : ZMod (P n)) ^ (4 * n) * ·) := by
  have h : IsUnit (2 : ZMod (P n)) := by
    have hc : Nat.Coprime 2 (P n) := by
      unfold P
      exact Nat.Coprime.pow_right _ (by norm_num)
    simpa using (ZMod.isUnit_iff_coprime 2 (P n)).2 hc
  exact IsUnit.isUnit_iff_mulLeft_bijective.mp (h.pow _)

private lemma fiber_at {n : ℕ} {p : ℤ → Prop} {y : ℤ} {u : ZMod (P n)} :
    u ∈ fiber n p y ↔ p (y + 3 * (u.val : ℤ)) := by
  classical
  simp [fiber]

private lemma slice_at {n : ℕ} {r : ℤ → Prop} {z : ℤ} {u : ZMod (P n)} :
    u ∈ slice n r z ↔ r (z + Q * (u.val : ℤ)) := by
  classical
  simp [slice]

/-- Every difference of a source fiber element and an allowed shift is
the rescaled coordinate of a reachable slice element. -/
lemma forward_sum {n : ℕ} {p r : ℤ → Prop} {z y : ℤ} (h : Link n p r)
    (hz : ¬ (3 : ℤ) ∣ z) (hy : ¬ (3 : ℤ) ∣ y) :
    (fiber n p y + (-shifts n z y)).card ≤ (slice n r z).card := by
  classical
  rw [← card_image_of_injective (slice n r z) (scale_bijective n).1]
  apply card_le_card
  intro v hv
  obtain ⟨x, hx, s, hs, rfl⟩ := Finset.mem_add.mp hv
  obtain ⟨t, ht, rfl⟩ := Finset.mem_neg.mp hs
  obtain ⟨u, hu⟩ := (scale_bijective n).2 (x + -t)
  change (2 : ZMod (P n)) ^ (4 * n) * u = x + -t at hu
  refine mem_image.mpr ⟨u, ?_, hu⟩
  refine slice_at.mpr (h z y hz hy u t ht ?_)
  rw [hu, add_assoc, neg_add_cancel, add_zero]
  exact fiber_at.mp hx

/-- The same rescaling sends a missed slice into the complement of the
source fiber for every allowed shift. -/
lemma back_sum {n : ℕ} {p r : ℤ → Prop} {z y : ℤ} (h : Link n p r)
    (hz : ¬ (3 : ℤ) ∣ z) (hy : ¬ (3 : ℤ) ∣ y) :
    ∃ A : Finset (ZMod (P n)), A.card = (slice n (fun x => ¬ r x) z).card ∧
      (A + shifts n z y).card ≤ (fiber n (fun x => ¬ p x) y).card := by
  classical
  refine ⟨(slice n (fun x => ¬ r x) z).image ((2 : ZMod (P n)) ^ (4 * n) * ·),
    card_image_of_injective _ (scale_bijective n).1, card_le_card ?_⟩
  intro v hv
  obtain ⟨s, hs, t, ht, rfl⟩ := Finset.mem_add.mp hv
  obtain ⟨u, hu, rfl⟩ := mem_image.mp hs
  refine fiber_at.mpr (fun hp => ?_)
  exact (slice_at.mp hu) (h z y hz hy u t ht hp)

end Route
