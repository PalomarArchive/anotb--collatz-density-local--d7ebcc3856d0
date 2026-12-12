module

public import Level.Five.LiftPrice
public import Level.Five.WarmTable

/-!
# From a single reachable digit to large failure deficits

Each descending band has a positive number of repetitions. Starting
in any one successful digit therefore gives the final bound in every
unit digit. At 690 thousandths this leaves a strict minority for
failure, and the ascending bands can start from the opposite bound.
-/

@[expose] public section

namespace FourRoute

open Finset
open Route (P fiber fiber_compl loss)

/-- Descend from one specified digit to an arbitrary unit digit. -/
private theorem good_band {q n e a b k m R L g : ℕ} {G : ℕ → Prop} {y z : ℤ}
    (hb : PriceBand a b n k m R L g) (hq : q < n)
    (hy : ¬ (3 : ℤ) ∣ y) (hz : ¬ (3 : ℤ) ∣ z)
    (hs : GoodAt q G n e ((b : ℝ) / 1000) y) :
    GoodAt q G (n + 4 * k) (e + k * (m + 371)) ((a : ℝ) / 1000) z := by
  let Y : ℕ → ℤ := fun i => if i = 0 then y else z
  have hY (i : ℕ) : ¬ (3 : ℤ) ∣ Y i := by
    unfold Y
    split
    · exact hy
    · exact hz
  let F := fun i : ℕ =>
    fiber (n + 4 * i) (Can q G (n + 4 * i) (e + i * (m + 371))) (Y i)
  let d := fun i : ℕ => loss (n + 4 * i) (F i).card
  have hbase : (F 0).Nonempty ∧ d 0 ≤ (b : ℝ) / 1000 := by
    simpa only [d, F, Y, Nat.mul_zero, Nat.zero_mul, Nat.add_zero, ite_true, GoodAt] using hs
  have hstep (i : ℕ) (hi : i < k) (hF : (F i).Nonempty) :
      (F (i + 1)).Nonempty ∧ d (i + 1) ≤ d i ∧
        ((a : ℝ) / 1000 ≤ d i → d (i + 1) + (g : ℝ) / 1000000000 ≤ d i) := by
    obtain ⟨hn, _, hm, hprec⟩ := hb.precision (u := n + 4 * i) (by omega) (by omega)
    have hp := good_once hb.check hn hm hprec (by omega : q < n + 4 * i)
      (hY i) (hY (i + 1)) (G := G) (e := e + i * (m + 371)) hF
    unfold d F
    rw [show n + 4 * (i + 1) = n + 4 * i + 4 by omega,
      show e + (i + 1) * (m + 371) = e + i * (m + 371) + (m + 371) by ring]
    exact hp
  have hne : ∀ i ≤ k, (F i).Nonempty := by
    intro i
    induction i with
    | zero => exact fun _ => hbase.1
    | succ i ih =>
      intro hi
      exact (hstep i hi (ih (Nat.le_of_succ_le hi))).1
  have hf := hne k le_rfl
  have hd := hb.descend (d := d) hbase.2 (fun i hi => (hstep i hi (hne i hi.le)).2)
  have hk : Y k = z := ite_eq_right (Nat.ne_of_gt hb.1)
  unfold d F at hd
  unfold F at hf
  rw [hk] at hf hd
  exact ⟨hf, hd⟩

theorem good_step (q : ℕ) (G : ℕ → Prop) : Warm.Step false (Good q G) := by
  intro a b n e k m R L g hb h
  change Good q G n e b at h
  change Good q G (n + 4 * k) (e + k * (m + 371)) a
  obtain ⟨hq, ⟨y, hy, hs⟩, _⟩ := h
  have hall (z : ℤ) (hz : ¬ (3 : ℤ) ∣ z) := good_band hb hq hy hz hs
  exact ⟨by omega, ⟨y, hy, hall y hy⟩, fun _ => hall⟩

/-- Both success fibers occupy more than half their digits at the turn. -/
theorem good_to_bad {q n e : ℕ} {G : ℕ → Prop} :
    Good q G n e 690 → Bad q G n e 690 := by
  intro h
  refine ⟨h.1, ?_⟩
  intro y hy hne
  obtain ⟨ha, hd⟩ := h.2.2 le_rfl y hy
  rw [show ((690 : ℕ) : ℝ) = 690 by norm_num] at hd ⊢
  have hh := price_turn ha.card_pos hd (fiber_compl n (Can q G n e) y).le
  exact (hh.resolve_left (ne_of_gt hne.card_pos)).le

theorem bad_step (q : ℕ) (G : ℕ → Prop) : Warm.Step true (Bad q G) := by
  intro a b n e k m R L g hb h
  change BadReal q G n e ((a : ℝ) / 1000) at h
  have hi : ∀ i ≤ k, BadReal q G (n + 4 * i) (e + i * (m + 371))
      ((a : ℝ) / 1000 + (i : ℝ) * ((g : ℝ) / 1000000000)) := by
    intro i
    induction i with
    | zero =>
      intro _
      simpa only [Nat.mul_zero, Nat.zero_mul, Nat.add_zero, Nat.cast_zero, zero_mul, add_zero]
        using h
    | succ i ih =>
      intro hik
      obtain ⟨hn, _, hm, hprec⟩ := hb.precision (u := n + 4 * i) (by omega) (by omega)
      have hnext := (ih (Nat.le_of_succ_le hik)).price hb.check hn hm hprec
        (le_add_of_nonneg_right (by positivity))
      rw [show n + 4 * (i + 1) = n + 4 * i + 4 by omega,
        show e + (i + 1) * (m + 371) = e + i * (m + 371) + (m + 371) by ring,
        show (a : ℝ) / 1000 + ((i + 1 : ℕ) : ℝ) * ((g : ℝ) / 1000000000) =
          (a : ℝ) / 1000 + (i : ℝ) * ((g : ℝ) / 1000000000) + (g : ℝ) / 1000000000 by
          push_cast
          ring]
      exact hnext
  exact (hi k le_rfl).mono hb.increment

/-- The checked warm schedule ends at loss 1500, before the final letter is charged. -/
theorem warm {G : ℕ → Prop} (h : Good 99652 G 99653 0 22000) :
    BadReal 99652 G 150553 2533749312 1500 := by
  have hturn := good_to_bad (Warm.descent (good_step _ G) h)
  have hend := Warm.ascent (bad_step _ G) hturn
  unfold Bad at hend
  rw [show ((1500000 : ℕ) : ℝ) / 1000 = 1500 by norm_num] at hend
  exact hend

end FourRoute
end
