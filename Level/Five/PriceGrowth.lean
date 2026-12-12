module

public import Level.Five.Price
public import Level.Five.PriceLift
public import Level.Route.MPetridis

/-!
# Growth of ternary sets under four-letter moves

A single minimizing subset controls all iterated sumsets. Lifting this
subset and its translates to the binary interval gives the hypotheses
of the price estimate. Any upper bound on log growth can be used,
so a failed price test implies a strict growth increment.
-/

@[expose] public section

namespace FourRoute

open Finset Real
open scoped Pointwise
open Route (P loss)
open Route.Moment (volume)

private theorem price_translate {n m r : ℕ} {A S : Finset (ZMod (P n))}
    (hr : ∃ b : ZMod (P n), ∀ x y : ℕ,
      x < 2 ^ m → y < 2 ^ m → Hit m r x y → (y : ZMod (P n)) - x + b ∈ S) :
    ∃ B : Finset (ZMod (P n)), B.card = (A + S).card ∧
      dest m (priceLifts n m A) r ⊆ priceLifts n m B := by
  classical
  obtain ⟨b, hb⟩ := hr
  refine ⟨(A + S) + {-b}, card_add_singleton _ _, ?_⟩
  intro y hy
  rw [dest, mem_filter, mem_range] at hy
  obtain ⟨ylt, x, hx, hit⟩ := hy
  rw [priceLifts, mem_filter, mem_range] at hx ⊢
  refine ⟨ylt, ?_⟩
  have he := hb x y hx.1 ylt hit
  have hs := Finset.add_mem_add (Finset.add_mem_add hx.2 he) (mem_singleton_self (-b))
  rw [← add_assoc, add_sub_cancel, add_neg_cancel_right] at hs
  exact hs

private theorem price_power {s g c : ℝ} {k : ℕ}
    (hs : 0 ≤ s) (hg : 0 ≤ g) (h : s ≤ exp g) (hk : (k : ℝ) ≤ c) :
    s ^ k ≤ exp (c * g) := by
  refine (pow_le_pow_left₀ hs h k).trans ?_
  rw [← exp_nat_mul, Real.exp_le_exp]
  exact mul_le_mul_of_nonneg_right hk hg

private theorem price_min {n m : ℕ} (hn : 60000 ≤ n) (hm : 317 * n ≤ 200 * (m - 22))
    {T X : Finset (ZMod (P n))} {g ρ t : ℝ}
    (hr : Realizes n m T) (hx : X.Nonempty)
    (hh : ∀ k : ℕ, ((X + k • T).card : ℝ) ≤ ((X + T).card / (X.card : ℝ)) ^ k * X.card)
    (hρ : 0 < ρ) (hρ₁ : ρ < 1) (hg : 0 ≤ g) (hgap : g < 3 * t)
    (hmin : (X + T).card / (X.card : ℝ) ≤ exp g) :
    (1 - ρ) * loss n X.card ≤
      (1 - ρ) * m * t ^ 2 / (8 * ρ) + 204 * g + g / (3 * t - g) + 0.000002 := by
  have hpc : (0 : ℝ) < P n := by unfold P; positivity
  have hxc : (0 : ℝ) < X.card := by exact_mod_cast hx.card_pos
  have hexp : exp (-(loss n X.card)) = X.card / (P n : ℝ) := by
    rw [loss, exp_neg, exp_log (by positivity), inv_div]
  refine price_dest (X := priceLifts n m X) (filter_subset _ _) hρ hρ₁ hg
    (by linarith only [hgap]) ?_ ?_
  · rw [hexp]
    exact (price_lift_bounds hn hm X).1
  intro r hrt
  obtain ⟨B, hb, hB⟩ := price_translate (A := X) (S := pay r • T) (hr.2 r hrt)
  have hvol : volume m (dest m (priceLifts n m X) r) ≤ volume m (priceLifts n m B) :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card hB)) (by positivity)
  have hpay : (pay r : ℝ) ≤ 204 + (r : ℝ) / 3 := by
    have he : pay r * 3 ≤ 204 * 3 + r := by unfold pay numRows; omega
    have he' : (pay r : ℝ) * 3 ≤ 204 * 3 + r := by exact_mod_cast he
    linarith only [he']
  have hcard : (B.card : ℝ) ≤ exp ((204 + (r : ℝ) / 3) * g) * X.card := by
    rw [hb]
    refine (hh (pay r)).trans (mul_le_mul_of_nonneg_right ?_ hxc.le)
    exact price_power (div_nonneg (Nat.cast_nonneg _) hxc.le) hg hmin hpay
  apply hvol.trans
  apply (price_lift_bounds hn hm B).2.trans
  rw [exp_add, hexp]
  calc
    _ ≤ 1.0000003 * (exp ((204 + (r : ℝ) / 3) * g) * X.card / P n) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hcard hpc.le) (by norm_num)
    _ = _ := by ring

/-- An upper bound on the log growth of a nonempty set pays for its deficit. -/
theorem price_growth_le {n m : ℕ} (hn : 60000 ≤ n) (hm : 317 * n ≤ 200 * (m - 22))
    {T A : Finset (ZMod (P n))} {g ρ t : ℝ}
    (hr : Realizes n m T) (ha : A.Nonempty) (hρ : 0 < ρ) (hρ₁ : ρ < 1)
    (hbound : log ((A + T).card / (A.card : ℝ)) ≤ g) (hgap : g < 3 * t) :
    (1 - ρ) * loss n A.card ≤
      (1 - ρ) * m * t ^ 2 / (8 * ρ) + 204 * g + g / (3 * t - g) + 0.000002 := by
  obtain ⟨X, hxa, hx, hmin, hpow⟩ := Route.Moment.minimize (T := T) ha
  have hp : (0 : ℝ) < P n := by unfold P; positivity
  have hx0 : (0 : ℝ) < X.card := by exact_mod_cast hx.card_pos
  have ha0 : (0 : ℝ) < A.card := by exact_mod_cast ha.card_pos
  have hd : loss n A.card ≤ loss n X.card :=
    log_le_log (div_pos hp ha0)
      (div_le_div_of_nonneg_left hp.le hx0 (Nat.cast_le.mpr (card_le_card hxa)))
  have hr1 : 1 ≤ (A + T).card / (A.card : ℝ) := by
    apply (one_le_div ha0).2
    exact_mod_cast (card_le_card_add_right hr.1 : A.card ≤ (A + T).card)
  have hg : 0 ≤ g := (log_nonneg hr1).trans hbound
  refine (mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr hρ₁.le)).trans
    (price_min hn hm hr hx hpow hρ hρ₁ hg hgap (hmin.trans ?_))
  exact (log_le_iff_le_exp (lt_of_lt_of_le zero_lt_one hr1)).mp hbound

/-- Reflection gives the same estimate for adding the opposite shifts. -/
theorem price_growth_neg_le {n m : ℕ} (hn : 60000 ≤ n) (hm : 317 * n ≤ 200 * (m - 22))
    {T A : Finset (ZMod (P n))} {g ρ t : ℝ}
    (hr : Realizes n m T) (ha : A.Nonempty) (hρ : 0 < ρ) (hρ₁ : ρ < 1)
    (hbound : log ((A + -T).card / (A.card : ℝ)) ≤ g) (hgap : g < 3 * t) :
    (1 - ρ) * loss n A.card ≤
      (1 - ρ) * m * t ^ 2 / (8 * ρ) + 204 * g + g / (3 * t - g) + 0.000002 := by
  have hc : (-A + T).card = (A + -T).card := by
    rw [← Finset.card_neg (A + -T), neg_add, neg_neg]
  have h := price_growth_le hn hm hr ha.neg hρ hρ₁ (g := g) (t := t)
  rw [hc, Finset.card_neg] at h
  exact h hbound hgap

/-- The price inequality at the observed growth, for either sign of the shifts. -/
theorem price_growth {n m : ℕ} (hn : 60000 ≤ n) (hm : 317 * n ≤ 200 * (m - 22))
    {T A : Finset (ZMod (P n))} {ρ t : ℝ}
    (hr : Realizes n m T ∨ Realizes n m (-T)) (ha : A.Nonempty)
    (hρ : 0 < ρ) (hρ₁ : ρ < 1) (hgap : log ((A + T).card / (A.card : ℝ)) < 3 * t) :
    let g := log ((A + T).card / (A.card : ℝ))
    (1 - ρ) * loss n A.card ≤
      (1 - ρ) * m * t ^ 2 / (8 * ρ) + 204 * g + g / (3 * t - g) + 0.000002 := by
  rcases hr with hr | hr
  · exact price_growth_le hn hm hr ha hρ hρ₁ le_rfl hgap
  · have h := price_growth_neg_le hn hm hr ha hρ hρ₁
      (g := log ((A + T).card / (A.card : ℝ))) (t := t)
    rw [neg_neg] at h
    exact h le_rfl hgap

theorem price_loss_drop {n : ℕ} {T A : Finset (ZMod (P n))}
    (hT : T.Nonempty) (hA : A.Nonempty) :
    loss n A.card - loss n (A + T).card = log ((A + T).card / (A.card : ℝ)) := by
  have hp : (0 : ℝ) < P n := by unfold P; positivity
  have ha : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hb : (0 : ℝ) < (A + T).card := by exact_mod_cast (hA.add hT).card_pos
  unfold loss
  rw [log_div hp.ne' ha.ne', log_div hp.ne' hb.ne', log_div hb.ne' ha.ne']
  ring

end FourRoute
end
