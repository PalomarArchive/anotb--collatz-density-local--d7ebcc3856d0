module

public import Level.Route.MPetridis

/-! # From the weighted estimates to a drop in the logarithmic potential -/

@[expose] public section
namespace Route.Moment
open Finset Real
open scoped Pointwise

private theorem phi_drop {n : ℕ} (hn : Window n) {x y : ℝ} (hy : 1 / 2 ≤ y)
    (h : 88 * sqrt x / sqrt n ≤ x - y ∨ x / 2 ^ 105 ≤ x - y) :
    phi y + 44 / sqrt n ≤ phi x := by
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by have := hn.1; omega)
  have hy0 : 0 < y := by linarith only [hy]
  have hyx : y ≤ x := by
    rcases h with h | h
    · exact sub_nonneg.mp (le_trans (by positivity) h)
    · linarith only [hy, h]
  have hx0 := hy0.trans_le hyx
  have hn' := Real.sqrt_pos_of_pos hn0
  have hs := Real.sqrt_le_sqrt hyx
  have hl := Real.log_le_log hy0 hyx
  unfold phi
  rcases h with h | h
  · have hs' : 44 / sqrt n ≤ sqrt x - sqrt y := by
      apply le_of_mul_le_mul_left _ (show 0 < 2 * sqrt x by positivity)
      rw [← mul_div_assoc]
      nlinarith only [h, sq_nonneg (sqrt x - sqrt y), Real.sq_sqrt hx0.le,
        Real.sq_sqrt hy0.le, show 2 * sqrt x * 44 / sqrt n = 88 * sqrt x / sqrt n by ring]
    linarith only [hs', hl]
  · have hlog : (1 : ℝ) / 2^105 ≤ log x - log y := by
      have hh := Real.one_sub_inv_le_log_of_pos (div_pos hx0 hy0)
      rw [inv_div, log_div hx0.ne' hy0.ne'] at hh
      apply le_trans _ hh
      have hb : y / x ≤ 1 - 1 / 2^105 :=
        (div_le_iff₀ hx0).mpr (by linarith only [h])
      linarith only [hb]
    have hsN : (2:ℝ)^55 * 44 ≤ sqrt n := by
      rw [Real.le_sqrt (by norm_num) hn0.le]
      have hb : (2:ℝ)^121 ≤ (n:ℝ) := by exact_mod_cast hn.1
      exact le_trans (by norm_num) hb
    have hinc : 44 / sqrt n ≤ (2:ℝ)^50 * (1 / 2^105) :=
      (div_le_iff₀ hn').mpr (by linarith only [hsN])
    linarith only [hs, hlog, hinc]

private theorem growth_loss {n : ℕ} {T A : Finset (ZMod (P n))}
    (hT : T.Nonempty) (hA : A.Nonempty) :
    loss n A.card - loss n (A + T).card =
      log ((A + T).card / (A.card : ℝ)) := by
  have hp : (0:ℝ) < P n := by unfold P; positivity
  have ha : (0:ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hb : (0:ℝ) < (A+T).card := by exact_mod_cast (hA.add hT).card_pos
  unfold loss
  rw [log_div hp.ne' ha.ne', log_div hp.ne' hb.ne', log_div hb.ne' ha.ne']
  ring

theorem grows {n : ℕ} (hn : Window n) {T : Finset (ZMod (P n))}
    (hr : Realizes n T) (hl : LiftBounds) (hc : CostBound) : Grows n T := by
  refine ⟨hr.1, ?_⟩
  intro A ha hd
  obtain ⟨X,hxa,hx,hmin,hpow⟩ := minimize (T := T) ha
  have hp : (0:ℝ) < P n := by unfold P; positivity
  have hx0 : (0:ℝ) < X.card := by exact_mod_cast hx.card_pos
  have ha0 : (0:ℝ) < A.card := by exact_mod_cast ha.card_pos
  have hxt : (0:ℝ) < (X+T).card := by exact_mod_cast (hx.add hr.1).card_pos
  have hat : (0:ℝ) < (A+T).card := by exact_mod_cast (ha.add hr.1).card_pos
  have ha' : loss n (A+T).card ≤ loss n A.card := by
    exact log_le_log (div_pos hp hat)
      (div_le_div_of_nonneg_left hp.le ha0 (by exact_mod_cast
        (card_le_card_add_right hr.1 : A.card ≤ (A+T).card)))
  have hx' : loss n A.card ≤ loss n X.card :=
    log_le_log (div_pos hp ha0)
      (div_le_div_of_nonneg_left hp.le hx0 (Nat.cast_le.mpr (card_le_card hxa)))
  have hh := growth_of_min hl hc hn hr hx (hd.trans (ha'.trans hx')) hpow
  apply phi_drop hn hd
  rw [growth_loss hr.1 ha]
  have hlog := log_le_log (div_pos hxt hx0) hmin
  rcases hh with h | h
  · left
    apply le_trans _ (h.trans hlog)
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hx') (by norm_num)) (by positivity)
  · right
    exact le_trans (div_le_div_of_nonneg_right hx' (by positivity)) (h.trans hlog)

theorem grows_neg {n : ℕ} {T : Finset (ZMod (P n))} (h : Grows n T) : Grows n (-T) := by
  refine ⟨h.1.neg, ?_⟩
  intro A ha hd
  have hc : (-A + T).card = (A + -T).card := by
    rw [← Finset.card_neg (A + -T), neg_add, neg_neg]
  have hm := h.2 (-A) ha.neg
  rw [hc, Finset.card_neg] at hm
  exact hm hd

end Route.Moment
