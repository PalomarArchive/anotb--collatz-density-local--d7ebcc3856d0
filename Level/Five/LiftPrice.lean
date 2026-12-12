module

public import Level.Five.LiftPad
public import Level.Five.PriceBand

/-!
# Price increments for success and failure fibers

Use the opposite shifts for the least successful slice.
Use positive shifts for the largest failure slice.
-/

@[expose] public section

namespace FourRoute

open Finset
open scoped Pointwise
open Route (P fiber loss)

variable {q n e m a R L g : ℕ} {G : ℕ → Prop}

/-- Every new unit digit has at most the old loss. Above the lower
endpoint of the band, it also pays the certified decrement. -/
theorem good_once {y z : ℤ} (hprice : PriceCheck a m R L g)
    (hn : 60000 ≤ n) (hm : m < 260000) (hprec : 317 * n ≤ 200 * (m - 22))
    (hq : q < n) (hy : ¬ (3 : ℤ) ∣ y) (hz : ¬ (3 : ℤ) ∣ z)
    (ha : (fiber n (Can q G n e) y).Nonempty) :
    let A := fiber n (Can q G n e) y
    let B := fiber (n + 4) (Can q G (n + 4) (e + (m + 371))) z
    B.Nonempty ∧ loss (n + 4) B.card ≤ loss n A.card ∧
      ((a : ℝ) / 1000 ≤ loss n A.card →
        loss (n + 4) B.card + (g : ℝ) / 1000000000 ≤ loss n A.card) := by
  have hn' : 1 ≤ n := by omega
  obtain ⟨w, hw, hsmall⟩ :=
    small_slice hn' (Can q G (n + 4) (e + (m + 371))) hz
  have hr := realizes_shifts (n := n) hm (le_refl (m + 371)) hw y
  have hcard := (Nat.mul_le_mul_right (3 ^ 4)
    (forward_sum (can_link hq G e (m + 371)) hw hy)).trans hsmall
  have hp := Nat.mul_pos (ha.add hr.1.neg).card_pos (show 0 < 3 ^ 4 by positivity)
  have hout := loss_card (n + 4) hp hcard
  rw [loss_lift hn'] at hout
  refine ⟨card_pos.mp (hp.trans_le hcard),
    hout.trans (loss_card n ha.card_pos (card_le_card_add_right hr.1.neg)), ?_⟩
  intro hd
  have hdrop := hprice.drop hn hprec (T := -shifts n (m + 371) w y)
    (Or.inr (by rw [neg_neg]; exact hr)) ha hd
  exact (add_le_add hout le_rfl).trans hdrop.le

/-- The fixed increment applies to every nonempty failure slice. -/
theorem BadReal.price {d : ℝ} (h : BadReal q G n e d)
    (hprice : PriceCheck a m R L g) (hn : 60000 ≤ n)
    (hm : m < 260000) (hprec : 317 * n ≤ 200 * (m - 22))
    (hd : (a : ℝ) / 1000 ≤ d) :
    BadReal q G (n + 4) (e + (m + 371)) (d + (g : ℝ) / 1000000000) := by
  apply h.block (by omega)
  intro z hz A ha hA
  have hr := realizes_shifts (n := n) hm (le_refl (m + 371)) hz 1
  have hmid := loss_card n ha.card_pos (card_le_card_add_right hr.1)
  have hdrop := hprice.drop hn hprec (Or.inl hr) ha (hd.trans (hA.trans hmid))
  exact (add_le_add hA le_rfl).trans hdrop.le

end FourRoute
end
