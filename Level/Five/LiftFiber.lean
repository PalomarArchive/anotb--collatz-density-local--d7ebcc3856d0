module

public import Level.Five.LiftDefs
import all Level.Route.Fiber

/-!
# Slices of a four-letter lift

Separate the low four ternary digits in a coordinate. The least
successful slice gives a lower bound for the full success fiber.
The largest failure slice gives the reverse comparison.
-/

@[expose] public section

namespace FourRoute

open Finset Real
open scoped Pointwise
open Route (P loss fiber)

noncomputable def slice (n : ℕ) (p : ℤ → Prop) (z : ℤ) : Finset (ZMod (P n)) := by
  classical
  exact univ.filter fun u => p (z + Q * (u.val : ℤ))

lemma P_next {n : ℕ} (hn : 1 ≤ n) : P (n + 4) = 3 ^ 4 * P n := by
  unfold P
  rw [show n + 4 - 1 = 4 + (n - 1) by omega, pow_add]

theorem fiber_count {n : ℕ} (hn : 1 ≤ n) (p : ℤ → Prop) (y : ℤ) :
    (fiber (n + 4) p y).card =
      ∑ r ∈ range (3 ^ 4), (slice n p (y + 3 * (r : ℤ))).card := by
  classical
  unfold fiber slice
  rw [Route.count_representatives, P_next hn, Route.sum_digit_blocks]
  refine sum_congr rfl fun r _ => ?_
  rw [Route.count_representatives]
  refine sum_congr rfl fun k _ => ?_
  have h : y + 3 * ((↑(3 ^ 4 * k + r : ℕ)) : ℤ) =
      y + 3 * (r : ℤ) + Q * (k : ℤ) := by
    unfold Q
    push_cast
    ring
  rw [h]

lemma scale_bijective (n D : ℕ) :
    Function.Bijective ((2 : ZMod (P n)) ^ D * ·) := by
  have h : IsUnit (2 : ZMod (P n)) := by
    have hc : Nat.Coprime 2 (P n) := by
      unfold P
      exact Nat.Coprime.pow_right _ (by norm_num)
    simpa using (ZMod.isUnit_iff_coprime 2 (P n)).2 hc
  exact IsUnit.isUnit_iff_mulLeft_bijective.mp (h.pow _)

lemma fiber_at {n : ℕ} {p : ℤ → Prop} {y : ℤ} {u : ZMod (P n)} :
    u ∈ fiber n p y ↔ p (y + 3 * (u.val : ℤ)) := by
  classical
  simp [fiber]

lemma slice_at {n : ℕ} {r : ℤ → Prop} {z : ℤ} {u : ZMod (P n)} :
    u ∈ slice n r z ↔ r (z + Q * (u.val : ℤ)) := by
  classical
  simp [slice]

/-- Every difference of a source fiber element and an allowed shift is
the rescaled coordinate of a reachable slice element. -/
lemma forward_sum {n D : ℕ} {p r : ℤ → Prop} {z y : ℤ} (h : Link n D p r)
    (hz : ¬ (3 : ℤ) ∣ z) (hy : ¬ (3 : ℤ) ∣ y) :
    (fiber n p y + (-shifts n D z y)).card ≤ (slice n r z).card := by
  classical
  rw [← card_image_of_injective (slice n r z) (scale_bijective n D).1]
  apply card_le_card
  intro v hv
  obtain ⟨x, hx, s, hs, rfl⟩ := Finset.mem_add.mp hv
  obtain ⟨t, ht, rfl⟩ := Finset.mem_neg.mp hs
  obtain ⟨u, hu⟩ := (scale_bijective n D).2 (x + -t)
  change (2 : ZMod (P n)) ^ D * u = x + -t at hu
  refine mem_image.mpr ⟨u, ?_, hu⟩
  refine slice_at.mpr (h z y hz hy u t ht ?_)
  rw [hu, add_assoc, neg_add_cancel, add_zero]
  exact fiber_at.mp hx

/-- The same rescaling sends a missed slice into the complement of the
source fiber for every allowed shift. -/
lemma back_sum {n D : ℕ} {p r : ℤ → Prop} {z y : ℤ} (h : Link n D p r)
    (hz : ¬ (3 : ℤ) ∣ z) (hy : ¬ (3 : ℤ) ∣ y) :
    ∃ A : Finset (ZMod (P n)), A.card = (slice n (fun x => ¬ r x) z).card ∧
      (A + shifts n D z y).card ≤ (fiber n (fun x => ¬ p x) y).card := by
  classical
  refine ⟨(slice n (fun x => ¬ r x) z).image ((2 : ZMod (P n)) ^ D * ·),
    card_image_of_injective _ (scale_bijective n D).1, card_le_card ?_⟩
  intro v hv
  obtain ⟨s, hs, t, ht, rfl⟩ := Finset.mem_add.mp hv
  obtain ⟨u, hu, rfl⟩ := mem_image.mp hs
  refine fiber_at.mpr (fun hp => ?_)
  exact (slice_at.mp hu) (h z y hz hy u t ht hp)

private lemma unit_shift {y : ℤ} (hy : ¬ (3 : ℤ) ∣ y) (r : ℕ) :
    ¬ (3 : ℤ) ∣ y + 3 * (r : ℤ) :=
  fun h => hy ((dvd_add_left (dvd_mul_right (3 : ℤ) (r : ℤ))).mp h)

theorem small_slice {n : ℕ} (hn : 1 ≤ n) (p : ℤ → Prop) {y : ℤ} (hy : ¬ (3 : ℤ) ∣ y) :
    ∃ z : ℤ, ¬ (3 : ℤ) ∣ z ∧ (slice n p z).card * 3 ^ 4 ≤ (fiber (n + 4) p y).card := by
  let f (r : ℕ) := (slice n p (y + 3 * (r : ℤ))).card
  obtain ⟨r, _, hr⟩ := exists_min_image (range (3 ^ 4)) f ⟨0, mem_range.mpr (by positivity)⟩
  refine ⟨y + 3 * (r : ℤ), unit_shift hy r, ?_⟩
  rw [fiber_count hn, Nat.mul_comm]
  simpa only [card_range, smul_eq_mul] using card_nsmul_le_sum _ f (f r) hr

theorem large_slice {n : ℕ} (hn : 1 ≤ n) (p : ℤ → Prop) {y : ℤ} (hy : ¬ (3 : ℤ) ∣ y) :
    ∃ z : ℤ, ¬ (3 : ℤ) ∣ z ∧ (slice n p z).card * 3 ^ 4 ≥ (fiber (n + 4) p y).card := by
  let f (r : ℕ) := (slice n p (y + 3 * (r : ℤ))).card
  obtain ⟨r, _, hr⟩ := exists_max_image (range (3 ^ 4)) f ⟨0, mem_range.mpr (by positivity)⟩
  refine ⟨y + 3 * (r : ℤ), unit_shift hy r, ?_⟩
  rw [fiber_count hn, Nat.mul_comm]
  simpa only [card_range, smul_eq_mul] using sum_le_card_nsmul _ f (f r) hr

lemma loss_card (n : ℕ) {k l : ℕ} (hk : 0 < k) (h : k ≤ l) :
    loss n l ≤ loss n k := by
  have hp : 0 < (P n : ℝ) := by unfold P; positivity
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have h' : (k : ℝ) ≤ l := by exact_mod_cast h
  exact log_le_log (div_pos hp (hk'.trans_le h'))
    (div_le_div_of_nonneg_left hp.le hk' h')

lemma loss_lift {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    loss (n + 4) (k * 3 ^ 4) = loss n k := by
  unfold loss
  rw [P_next hn, Nat.mul_comm k, Nat.cast_mul, Nat.cast_mul,
    mul_div_mul_left _ _ (by positivity)]

end FourRoute
end
