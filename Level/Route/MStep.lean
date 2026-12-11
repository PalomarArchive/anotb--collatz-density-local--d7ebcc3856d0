module

public import Level.Route.MDefs

/-!
# Passing the moment estimate through a routing link

Both directions compare two fibers with an intermediate sumset at the
smaller precision.  Only when the final loss is at least one half do
we need to apply the potential to positive arguments.
-/

@[expose] public section

namespace Route.Moment

open Finset Real
open scoped Pointwise

private lemma loss_card (n : ℕ) {k l : ℕ} (hk : 0 < k) (h : k ≤ l) :
    loss n l ≤ loss n k := by
  have hp : 0 < (P n : ℝ) := by unfold P; positivity
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have h' : (k : ℝ) ≤ l := by exact_mod_cast h
  exact log_le_log (div_pos hp (hk'.trans_le h'))
    (div_le_div_of_nonneg_left hp.le hk' h')

private lemma loss_lift {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    loss (n + 62) (k * 3 ^ 62) = loss n k := by
  unfold loss
  rw [P_next hn, Nat.mul_comm k, Nat.cast_mul, Nat.cast_mul,
    mul_div_mul_left _ _ (by positivity)]

/-- Compare both endpoints with the loss before and after adding the shifts. -/
private lemma drop_between {n i k j l : ℕ} {A T : Finset (ZMod (P n))}
    (hmin : min i j = n) (ha : A.Nonempty) (hg : Grows n T)
    (hin : loss n A.card ≤ loss i k) (hout : loss j l ≤ loss n (A + T).card) :
    Drops i k j l := by
  have hmid := loss_card n ha.card_pos (card_le_card_add_right hg.1)
  refine ⟨hout.trans (hmid.trans hin), ?_⟩
  intro h
  have hp : 0 < loss j l := lt_of_lt_of_le (by norm_num) h
  rw [← Nat.cast_min, hmin]
  calc
    phi (loss j l) + 44 / sqrt n
        ≤ phi (loss n (A + T).card) + 44 / sqrt n :=
          add_le_add (phi_mono hp hout) le_rfl
    _ ≤ phi (loss n A.card) := hg.2 A ha (h.trans hout)
    _ ≤ phi (loss i k) := phi_mono ((hp.trans_le hout).trans_le hmid) hin

/-- A small target slice gives the forward estimate. A large slice of
missing targets gives the estimate in the opposite direction. -/
theorem stepBounds : StepBounds := by
  intro n p r hw he hl y z hy hz
  have hn : 1 ≤ n := le_trans (by norm_num) hw.1
  constructor
  · intro h
    obtain ⟨t, ht, hsmall⟩ := small_slice hn r hz
    have hg := (he t y ht).2
    have hcard := (Nat.mul_le_mul_right (3 ^ 62) (forward_sum hl ht hy)).trans hsmall
    have hpos := Nat.mul_pos (h.add hg.1).card_pos (show 0 < 3 ^ 62 by positivity)
    refine ⟨card_pos.mp (hpos.trans_le hcard), ?_⟩
    have hout := loss_card (n + 62) hpos hcard
    rw [loss_lift hn] at hout
    exact drop_between (min_eq_left (Nat.le_add_right n 62)) h hg le_rfl hout
  · intro h
    obtain ⟨t, ht, hlarge⟩ := large_slice hn (fun x => ¬ r x) hz
    obtain ⟨A, hcard, hback⟩ := back_sum hl ht hy
    rw [← hcard] at hlarge
    have ha : A.Nonempty := by
      apply card_pos.mp
      have hpos := h.card_pos.trans_le hlarge
      by_contra! he
      rw [Nat.eq_zero_of_le_zero he, zero_mul] at hpos
      exact (lt_irrefl _) hpos
    have hg := (he t y ht).1
    have hpos := (ha.add hg.1).card_pos
    refine ⟨card_pos.mp (hpos.trans_le hback), ?_⟩
    have hin := loss_card (n + 62) h.card_pos hlarge
    rw [loss_lift hn] at hin
    exact drop_between (min_eq_right (Nat.le_add_right n 62)) ha hg hin
      (loss_card n hpos hback)

end Route.Moment
