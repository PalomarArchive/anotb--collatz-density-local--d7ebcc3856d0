module

public import Level.Six.Price
-- Reuse the finite counting lemma Route.Moment.lift_count from the earlier proof.
import all Level.Route.MLift

/-! # From the weighted estimate to a potential drop on each ternary fiber -/

@[expose] public section
namespace NineRoute

open Finset Real
open scoped Pointwise
open Route (P w width bits loss)
open Route.Moment (pt lifts volume)

def LiftBounds : Prop := ∀ (n : ℕ), Window n → ∀ A : Finset (ZMod (P n)),
    999 / 1000 * ((A.card : ℝ) / P n) ≤ volume (bits n) (lifts n A) ∧
    volume (bits n) (lifts n A) ≤ 1001 / 1000 * ((A.card : ℝ) / P n)

/-- Twenty-five groups already pay for a factor of a thousand.
Each further group can only improve the ratio. -/
private lemma many_periods {n : ℕ} (hn : Window n) :
    1000 * P n ≤ 2 ^ bits n := by
  have hn' := hn.1
  have hw : 25 ≤ w n := by unfold w; omega
  have he : n - 1 ≤ 151 * w n := by unfold w; omega
  have hb : bits n = 240 * w n := by unfold bits width; omega
  have hp : (3 : ℕ) ^ 151 ≤ 2 ^ 240 := by norm_num
  have h25 : 1000 * ((3 : ℕ) ^ 151) ^ 25 ≤ (2 ^ 240) ^ 25 := by norm_num
  calc
    1000 * P n ≤ 1000 * 3 ^ (151 * w n) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) he)
    _ = 1000 * (3 ^ 151) ^ w n := by rw [pow_mul]
    _ ≤ (2 ^ 240) ^ w n := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hw
      rw [hk, pow_add, pow_add, ← mul_assoc]
      exact Nat.mul_le_mul h25 (Nat.pow_le_pow_left hp k)
    _ = 2 ^ bits n := by rw [hb, pow_mul]

theorem liftBounds : LiftBounds := by
  intro n hn A
  obtain ⟨hl, hu⟩ := Route.Moment.lift_count n A (2 ^ bits n) (many_periods hn)
  have hp : (0 : ℝ) < P n := by unfold P; positivity
  unfold volume lifts
  constructor
  · rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast hl
  · rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast hu

private theorem translate_aux {n r : ℕ} {A S : Finset (ZMod (P n))}
    (hr : ∃ b : ZMod (P n), ∀ x y : ℕ,
      x < 2 ^ bits n → y < 2 ^ bits n → Hit (bits n) r x y →
        pt n y - pt n x + b ∈ S) :
    ∃ B : Finset (ZMod (P n)), B.card = (A + S).card ∧
      dest (bits n) (lifts n A) r ⊆ lifts n B := by
  classical
  obtain ⟨b, hb⟩ := hr
  refine ⟨(A + S) + {-b}, card_add_singleton _ _, ?_⟩
  intro y hy
  rw [dest, mem_filter, mem_range] at hy
  obtain ⟨ylt, x, hx, hit⟩ := hy
  rw [lifts, mem_filter, mem_range] at hx ⊢
  refine ⟨ylt, ?_⟩
  have he := hb x y hx.1 ylt hit
  have hs := Finset.add_mem_add (Finset.add_mem_add hx.2 he) (mem_singleton_self (-b))
  rw [← add_assoc, add_sub_cancel, add_neg_cancel_right] at hs
  exact hs

/-- Comparing volumes before and after lifting a minimizing set to binary words. -/
private theorem growth_of_min
    {n : ℕ} (hn : Window n) {T X : Finset (ZMod (P n))}
    (hr : Realizes n T) (hx : X.Nonempty)
    (hh : ∀ k : ℕ, ((X + k • T).card : ℝ) ≤ ((X + T).card / (X.card : ℝ)) ^ k * X.card) :
    let g := log ((X + T).card / (X.card : ℝ))
    loss n X.card ≤ (g * sqrt n / 7) ^ 2 / 4 + 135 * (g * sqrt n / 7) + 1 / 10 := by
  let g := log ((X + T).card / (X.card : ℝ))
  have hpc : (0 : ℝ) < P n := by unfold P; positivity
  have hxc : (0 : ℝ) < X.card := by exact_mod_cast hx.card_pos
  have hr1 : 1 ≤ (X + T).card / (X.card : ℝ) := by
    apply (one_le_div hxc).2
    exact_mod_cast (card_le_card_add_right hr.1 : X.card ≤ (X + T).card)
  have hg : 0 ≤ g := log_nonneg hr1
  have hexp : exp (-(loss n X.card)) = X.card / (P n : ℝ) := by
    rw [loss, exp_neg, exp_log (by positivity), inv_div]
  apply costBound n hn (lifts n X) (filter_subset _ _) (loss n X.card) g hg
  · rw [hexp]
    exact (liftBounds n hn X).1
  intro r hrt
  obtain ⟨B, hb, hB⟩ := translate_aux (A := X) (S := pay r • T) (hr.2 r hrt)
  have hvol : volume (bits n) (dest (bits n) (lifts n X) r) ≤ volume (bits n) (lifts n B) :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card hB)) (by positivity)
  have hpay : (pay r : ℝ) ≤ 2 * (extra : ℝ) + 1 + (r : ℝ) / 7 := by
    have he : pay r * 7 ≤ (2 * extra + 1) * 7 + r := by
      unfold pay numRows; omega
    have he' : (pay r : ℝ) * 7 ≤ (2 * (extra : ℝ) + 1) * 7 + r := by exact_mod_cast he
    linarith only [he']
  have hcard : (B.card : ℝ) ≤ exp (g * (2 * (extra : ℝ) + 1) + g * (r : ℝ) / 7) * X.card := by
    rw [hb]
    refine (hh (pay r)).trans (mul_le_mul_of_nonneg_right ?_ hxc.le)
    rw [← exp_log (lt_of_lt_of_le zero_lt_one hr1), ← exp_nat_mul, Real.exp_le_exp]
    change (pay r : ℝ) * g ≤ _
    linarith only [mul_le_mul_of_nonneg_left hpay hg]
  apply hvol.trans
  apply (liftBounds n hn B).2.trans
  rw [hexp]
  calc
    _ ≤ 1001 / 1000 * (exp (g * (2 * (extra : ℝ) + 1) + g * (r : ℝ) / 7) * X.card / P n) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hcard hpc.le) (by norm_num)
    _ = _ := by rw [exp_add]; ring

/-- A quadratic upper estimate on x bounds the linearized price from below. -/
private theorem price_linear {x z : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z)
    (h : x ≤ z ^ 2 / 4 + 135 * z) : 2 * x ≤ z * (sqrt x + 270) := by
  by_cases hbig : 2 * sqrt x ≤ z
  · calc
      2 * x = 2 * sqrt x * sqrt x := by rw [mul_assoc, mul_self_sqrt hx]
      _ ≤ z * sqrt x := mul_le_mul_of_nonneg_right hbig (sqrt_nonneg _)
      _ ≤ z * (sqrt x + 270) := mul_le_mul_of_nonneg_left (by linarith) hz
  linarith only [h, mul_le_mul_of_nonneg_left (le_of_not_ge hbig) hz]

private theorem potential_gap {x y : ℝ} (hy : 0 < y) (hx : 0 < x) :
    (x - y) * (sqrt x + 270) ≤
      2 * x * (sqrt x + 135 * log x - (sqrt y + 135 * log y)) := by
  have hs : x - y ≤ 2 * sqrt x * (sqrt x - sqrt y) := by
    linarith only [sq_nonneg (sqrt x - sqrt y), sq_sqrt hx.le, sq_sqrt hy.le]
  have hl : x - y ≤ x * (log x - log y) := by
    have hh := Real.one_sub_inv_le_log_of_pos (div_pos hx hy)
    rw [inv_div, log_div hx.ne' hy.ne'] at hh
    have hh' := mul_le_mul_of_nonneg_left hh hx.le
    rwa [mul_sub, mul_one, mul_div_cancel₀ _ hx.ne'] at hh'
  have hr : (x - y) * sqrt x ≤ 2 * x * (sqrt x - sqrt y) := by
    apply (mul_le_mul_of_nonneg_right hs (sqrt_nonneg x)).trans
    rw [show 2 * sqrt x * (sqrt x - sqrt y) * sqrt x =
      2 * (sqrt x) ^ 2 * (sqrt x - sqrt y) by ring, sq_sqrt hx.le]
  linarith only [hr, hl]

/-- The logarithmic term pays for the carry reserve down to loss one half. -/
theorem phi_drop {n : ℕ} (hn : Window n) {x y : ℝ} (hy : 1 / 2 ≤ y) (hyx : y ≤ x)
    (h : x ≤ ((x - y) * sqrt n / 7) ^ 2 / 4 + 135 * ((x - y) * sqrt n / 7) + 1 / 10) :
    phi y + 7 / sqrt n ≤ phi x := by
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by have := hn.1; omega)
  have hn' := Real.sqrt_pos_of_pos hn0
  have hx' : 0 < x - 1 / 10 := by linarith only [hy, hyx]
  have hy' : 0 < y - 1 / 10 := by linarith only [hy]
  have hz := div_nonneg (mul_nonneg (sub_nonneg.mpr hyx) hn'.le) (by norm_num : (0 : ℝ) ≤ 7)
  have hp := price_linear hx'.le hz (by linarith only [h])
  have hg := potential_gap hy' hx'
  rw [sub_sub_sub_cancel_right] at hg
  rw [add_comm, ← le_sub_iff_add_le, div_le_iff₀ hn']
  apply le_of_mul_le_mul_left _ (show 0 < 2 * (x - 1 / 10) by positivity)
  unfold phi
  linarith only [hp, mul_le_mul_of_nonneg_right hg hn'.le]

private theorem growth_loss {n : ℕ} {T A : Finset (ZMod (P n))}
    (hT : T.Nonempty) (hA : A.Nonempty) :
    loss n A.card - loss n (A + T).card =
      log ((A + T).card / (A.card : ℝ)) := by
  have hp : (0 : ℝ) < P n := by unfold P; positivity
  have ha : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hb : (0 : ℝ) < (A + T).card := by exact_mod_cast (hA.add hT).card_pos
  unfold loss
  rw [log_div hp.ne' ha.ne', log_div hp.ne' hb.ne', log_div hb.ne' ha.ne']
  ring

theorem grows {n : ℕ} (hn : Window n) {T : Finset (ZMod (P n))}
    (hr : Realizes n T) : Grows n T := by
  refine ⟨hr.1, ?_⟩
  intro A ha hd
  obtain ⟨X, hxa, hx, hmin, hpow⟩ := Route.Moment.minimize (T := T) ha
  have hp : (0 : ℝ) < P n := by unfold P; positivity
  have hx0 : (0 : ℝ) < X.card := by exact_mod_cast hx.card_pos
  have ha0 : (0 : ℝ) < A.card := by exact_mod_cast ha.card_pos
  have hxt : (0 : ℝ) < (X + T).card := by exact_mod_cast (hx.add hr.1).card_pos
  have hat : (0 : ℝ) < (A + T).card := by exact_mod_cast (ha.add hr.1).card_pos
  have ha' : loss n (A + T).card ≤ loss n A.card := by
    exact log_le_log (div_pos hp hat)
      (div_le_div_of_nonneg_left hp.le ha0 (by exact_mod_cast
        (card_le_card_add_right hr.1 : A.card ≤ (A + T).card)))
  have hx' : loss n A.card ≤ loss n X.card :=
    log_le_log (div_pos hp ha0)
      (div_le_div_of_nonneg_left hp.le hx0 (Nat.cast_le.mpr (card_le_card hxa)))
  have hh := growth_of_min hn hr hx hpow
  apply phi_drop hn hd ha'
  rw [growth_loss hr.1 ha]
  have hlog := log_le_log (div_pos hxt hx0) hmin
  have hratio : 1 ≤ (X + T).card / (X.card : ℝ) := by
    apply (one_le_div hx0).mpr
    exact_mod_cast (card_le_card_add_right hr.1 : X.card ≤ (X + T).card)
  have hnlog := log_nonneg hratio
  refine hx'.trans (hh.trans ?_)
  gcongr

theorem grows_neg {n : ℕ} {T : Finset (ZMod (P n))} (h : Grows n T) : Grows n (-T) := by
  refine ⟨h.1.neg, ?_⟩
  intro A ha hd
  have hc : (-A + T).card = (A + -T).card := by
    rw [← Finset.card_neg (A + -T), neg_add, neg_neg]
  have hm := h.2 (-A) ha.neg
  rw [hc, Finset.card_neg] at hm
  exact hm hd

end NineRoute
