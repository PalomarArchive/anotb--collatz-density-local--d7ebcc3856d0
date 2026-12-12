module

public import Level.Five.LiftFiber

/-!
# Propagating lower bounds on the failure deficit

A large failure slice maps into the old failure fiber for every shift.
For padding, one shift suffices, and pure doublings act bijectively on
the coordinate in a single digit.
-/

@[expose] public section

namespace FourRoute

open Finset
open scoped Pointwise
open Route (P fiber loss)

namespace BadReal

variable {q n e D : ℕ} {G : ℕ → Prop} {d d' : ℝ}

/-- It suffices to bound the loss of each potential failure slice whose
sumset lies in the failure fiber of digit one. -/
theorem block (h : BadReal q G n e d) (hD : 18 ≤ D)
    (hinc : ∀ z : ℤ, ¬ (3 : ℤ) ∣ z → ∀ A : Finset (ZMod (P n)), A.Nonempty →
      d ≤ loss n (A + shifts n D z 1).card → d' ≤ loss n A.card) :
    BadReal q G (n + 4) (e + D) d' := by
  have hq := h.1
  have hn : 1 ≤ n := by omega
  have h1 : ¬ (3 : ℤ) ∣ 1 := by norm_num
  refine ⟨by omega, ?_⟩
  intro y hy hnew
  obtain ⟨z, hz, hlarge⟩ := large_slice hn (fun x => ¬ Can q G (n + 4) (e + D) x) hy
  obtain ⟨A, hcard, hback⟩ := back_sum (can_link hq G e D) hz h1
  rw [← hcard] at hlarge
  have ha : A.Nonempty := by
    apply card_pos.mp
    have hpos := hnew.card_pos.trans_le hlarge
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he, zero_mul] at hpos
    exact (lt_irrefl _) hpos
  have hp := (ha.add (shifts_nonempty n hD hz 1)).card_pos
  have hold := h.2 1 h1 (card_pos.mp (hp.trans_le hback))
  have hbound := hinc z hz A ha (hold.trans (loss_card n hp hback))
  have hnew' := loss_card (n + 4) hnew.card_pos hlarge
  rw [loss_lift hn] at hnew'
  exact hbound.trans hnew'

/-- Extra doublings change the digit and rescale the coordinate. -/
theorem doubles (h : BadReal q G n e d) (D : ℕ) : BadReal q G n (e + D) d := by
  have hn : 1 ≤ n := Nat.succ_le_iff.mpr (Nat.zero_le q |>.trans_lt h.1)
  refine ⟨h.1, ?_⟩
  intro y hy hnew
  have hz : ¬ (3 : ℤ) ∣ 2 ^ D * y := by
    intro he
    have h2 := Int.prime_three.dvd_of_dvd_pow ((Int.prime_three.dvd_or_dvd he).resolve_right hy)
    norm_num at h2
  have hcard : (fiber n (fun x => ¬ Can q G n (e + D) x) y).card ≤
      (fiber n (fun x => ¬ Can q G n e x) (2 ^ D * y)).card := by
    rw [← card_image_of_injective _ (scale_bijective n D).1]
    apply card_le_card
    intro x hx
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
    refine fiber_at.mpr (fun hp => (fiber_at.mp hu) ?_)
    unfold Can
    rw [show e + D + 1 = D + (e + 1) by omega]
    apply Trace.Reaches.doubles_coord hn (z := 2 ^ D * y) (c := 0) (by ring) u
    rw [Int.cast_zero, add_zero]
    exact hp
  exact (h.2 _ hz (card_pos.mp (hnew.card_pos.trans_le hcard))).trans
    (loss_card n hnew.card_pos hcard)

/-- Spend k further blocks and any common budget of at least 18 per block. -/
theorem pad (h : BadReal q G n e d) {k : ℕ} (hD : 18 * k ≤ D) :
    BadReal q G (n + 4 * k) (e + D) d := by
  induction k generalizing D with
  | zero => simpa only [Nat.mul_zero, Nat.add_zero] using h.doubles D
  | succ k ih =>
    have hsmall := ih (D := D - 18) (by omega)
    rw [show n + 4 * (k + 1) = n + 4 * k + 4 by omega,
      show e + D = e + (D - 18) + 18 by omega]
    apply hsmall.block (le_refl 18)
    intro z hz A ha hd
    exact hd.trans (loss_card _ ha.card_pos (card_le_card_add_right
      (shifts_nonempty _ (le_refl 18) hz 1)))

end BadReal
end FourRoute
end
