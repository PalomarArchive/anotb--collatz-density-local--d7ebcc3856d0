module

public import Level.Route.Growth
public import Level.Route.Slices
public import Level.Route.MaxFiber

/-!
# Weighted loss across a routing link

A smallest target slice controls the forward density.  For the reverse
estimate choose a largest slice of the missing targets.  The factor of
three to the power 62 in the slice count cancels in the density ratio.
-/

@[expose] public section

namespace Route

open Finset
open scoped Pointwise

noncomputable def loss (n k : ℕ) : ℝ := Real.log ((P n : ℝ) / (k : ℝ))
noncomputable def scale (n : ℕ) : ℝ := (n : ℝ) ^ (487 / 400 : ℝ)

private lemma scale_nonnegative (n : ℕ) : 0 ≤ scale n :=
  Real.rpow_nonneg (Nat.cast_nonneg n) _

private lemma loss_anti (n : ℕ) {k l : ℕ} (hk : 0 < k) (h : k ≤ l) :
    loss n l ≤ loss n k := by
  have hp : 0 < (P n : ℝ) := by unfold P; positivity
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have h' : (k : ℝ) ≤ l := by exact_mod_cast h
  exact Real.log_le_log (div_pos hp (hk'.trans_le h'))
    (div_le_div_of_nonneg_left hp.le hk' h')

private lemma loss_next {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    loss (n + 62) (k * 3 ^ 62) = loss n k := by
  unfold loss
  rw [P_next hn, Nat.mul_comm k, Nat.cast_mul, Nat.cast_mul,
    mul_div_mul_left _ _ (by positivity)]

private lemma negate_cover {n : ℕ} {T : Finset (ZMod (P n))}
    (ht : cost n • T - cost n • T = univ) :
    cost n • (-T) - cost n • (-T) = univ := by
  rw [neg_nsmul, sub_eq_add_neg, neg_neg, add_comm, ← sub_eq_add_neg]
  exact ht

private lemma grow_sum {n : ℕ} (hs : Size n) {A T : Finset (ZMod (P n))}
    (ha : A.Nonempty) (ht : cost n • T - cost n • T = univ) :
    (A + T).Nonempty ∧ loss n (A + T).card * scale (n + 62) ≤ loss n A.card * scale n := by
  have hT : T.Nonempty := by
    by_contra h
    have hcost : cost n ≠ 0 := by unfold cost extra; positivity
    rw [not_nonempty_iff_eq_empty.mp h, nsmul_empty hcost, empty_sub] at ht
    exact univ_nonempty.ne_empty ht.symm
  refine ⟨ha.add hT, ?_⟩
  unfold loss scale
  rw [Nat.cast_add, Nat.cast_ofNat]
  exact growth hs A T ha ht

/-- A nonempty source fiber propagates to every unit target with controlled loss. -/
theorem fwd {n : ℕ} {p r : ℤ → Prop} (hs : Size n) (hc : Covers n) (hl : Link n p r)
    {y z : ℤ} (hy : ¬ (3 : ℤ) ∣ y) (hz : ¬ (3 : ℤ) ∣ z)
    (h : (fiber n p y).Nonempty) :
    (fiber (n + 62) r z).Nonempty ∧
    loss (n + 62) (fiber (n + 62) r z).card * scale (n + 62) ≤
      loss n (fiber n p y).card * scale n := by
  have hn : 1 ≤ n := le_trans (by norm_num) hs.1
  obtain ⟨t, ht, hsmall⟩ := small_slice hn r hz
  obtain ⟨hne, hg⟩ := grow_sum hs h (negate_cover (hc t y ht))
  have hcard := (Nat.mul_le_mul_right (3 ^ 62) (forward_sum hl ht hy)).trans hsmall
  have hpos := Nat.mul_pos hne.card_pos (show 0 < 3 ^ 62 by positivity)
  refine ⟨card_pos.mp (hpos.trans_le hcard), ?_⟩
  have hdrop := loss_anti (n + 62) hpos hcard
  rw [loss_next hn] at hdrop
  exact (mul_le_mul_of_nonneg_right hdrop (scale_nonnegative _)).trans hg

/-- A missing target forces a missing source in every unit fiber. -/
theorem bwd {n : ℕ} {p r : ℤ → Prop} (hs : Size n) (hc : Covers n) (hl : Link n p r)
    {y z : ℤ} (hy : ¬ (3 : ℤ) ∣ y) (hz : ¬ (3 : ℤ) ∣ z)
    (h : (fiber (n + 62) (fun x => ¬ r x) z).Nonempty) :
    (fiber n (fun x => ¬ p x) y).Nonempty ∧
    loss n (fiber n (fun x => ¬ p x) y).card * scale (n + 62) ≤
      loss (n + 62) (fiber (n + 62) (fun x => ¬ r x) z).card * scale n := by
  have hn : 1 ≤ n := le_trans (by norm_num) hs.1
  obtain ⟨t, ht, hlarge⟩ := large_slice hn (fun x => ¬ r x) hz
  obtain ⟨A, hcard, hback⟩ := back_sum hl ht hy
  rw [← hcard] at hlarge
  have ha : A.Nonempty := by
    apply card_pos.mp
    have hpos := h.card_pos.trans_le hlarge
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he, zero_mul] at hpos
    exact (lt_irrefl _) hpos
  obtain ⟨hne, hg⟩ := grow_sum hs ha (hc t y ht)
  refine ⟨card_pos.mp (hne.card_pos.trans_le hback), ?_⟩
  have hdrop := loss_anti n hne.card_pos hback
  have hstart := loss_anti (n + 62) h.card_pos hlarge
  rw [loss_next hn] at hstart
  exact (mul_le_mul_of_nonneg_right hdrop (scale_nonnegative _)).trans
    (hg.trans (mul_le_mul_of_nonneg_right hstart (scale_nonnegative _)))

end Route
