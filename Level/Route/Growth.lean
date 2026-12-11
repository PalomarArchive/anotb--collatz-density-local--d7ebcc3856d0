module

public import Level.Route.Defs

/-! # Logarithmic density growth from bounded additive covering -/

@[expose] public section

open Finset Real
open scoped Pointwise NNRat

namespace Route

private theorem growth_cost {n : ℕ} (hs : Size n) :
    (cost n + cost n) * 201 * 62 ≤ 200 * n := by
  have hn := hs.1
  have hw : w n * 150 ≤ n + 149 := Nat.div_mul_le_self _ _
  have hr := Nat.div_mul_le_self (w n) 5
  norm_num [cost, rows, extra] at hn ⊢
  linarith only [hn, hw, hr]

/-- The weight gained on increasing the modulus index by 62 is paid for by
the fractional decrease in the logarithmic density deficit. -/
private theorem weighted_drop {n k x y : ℝ} (hn : 0 < n) (hk : 0 < k)
    (hcost : k * 201 * 62 ≤ 200 * n) (hx : 0 ≤ x) (hd : x ≤ k * (x - y)) :
    y * (n + 62) ^ (201 / 200 : ℝ) ≤ x * n ^ (201 / 200 : ℝ) := by
  have hn' : 0 < n + 62 := by positivity
  have hl := Real.one_sub_inv_le_log_of_pos (div_pos hn hn')
  rw [inv_div, add_div, div_self hn.ne'] at hl
  have he : 1 - (n / (n + 62)) ^ (201 / 200 : ℝ) ≤ 201 / 200 * (62 / n) := by
    rw [Real.rpow_def_of_pos (div_pos hn hn')]
    linarith only [hl, Real.add_one_le_exp (Real.log (n / (n + 62)) * (201 / 200))]
  have hscale : k * (1 - (n / (n + 62)) ^ (201 / 200 : ℝ)) ≤ 1 := by
    calc
      _ ≤ k * (201 / 200 * (62 / n)) := mul_le_mul_of_nonneg_left he hk.le
      _ = k * 201 * 62 / (200 * n) := by ring
      _ ≤ 1 := (div_le_one (by positivity)).2 hcost
  have h : y ≤ x * (n / (n + 62)) ^ (201 / 200 : ℝ) := by
    apply le_of_mul_le_mul_left _ hk
    linarith only [hd, mul_le_mul_of_nonneg_right hscale hx]
  rw [Real.div_rpow hn.le hn'.le, ← mul_div_assoc] at h
  exact (le_div_iff₀ (by positivity)).1 h

/-- Plünnecke–Ruzsa applied to a difference set covering the whole group.
The logarithmic deficit is weighted by the modulus index to the power 201/200. -/
theorem growth {n : ℕ} (hs : Size n) (A T : Finset (ZMod (P n))) (ha : A.Nonempty)
    (hT : cost n • T - cost n • T = univ) :
    Real.log ((P n : ℝ) / (A + T).card) * (((n : ℝ) + 62) ^ (201 / 200 : ℝ)) ≤
      Real.log ((P n : ℝ) / A.card) * ((n : ℝ) ^ (201 / 200 : ℝ)) := by
  have hpr := Finset.pluennecke_ruzsa_inequality_nsmul_sub_nsmul_add ha T (cost n) (cost n)
  rw [hT, Finset.card_univ, ZMod.card] at hpr
  have hr := (NNRat.cast_le (K := ℝ)).2 hpr
  rw [NNRat.cast_mul, NNRat.cast_pow, NNRat.cast_div] at hr
  simp only [NNRat.cast_natCast] at hr
  have hp : 0 < (P n : ℝ) := by unfold P; positivity
  have ha' : 0 < (A.card : ℝ) := by exact_mod_cast ha.card_pos
  have hk : 0 < cost n + cost n := by unfold cost extra; positivity
  have hb : 0 < ((A + T).card : ℝ) := by
    by_contra! h
    have h0 := le_antisymm h (Nat.cast_nonneg _)
    rw [h0, zero_div, zero_pow hk.ne', zero_mul] at hr
    exact hp.not_ge hr
  have hx : 0 ≤ Real.log ((P n : ℝ) / A.card) := by
    apply Real.log_nonneg
    apply (one_le_div ha').2
    have h := A.card_le_univ
    rw [ZMod.card] at h
    exact_mod_cast h
  have hn : 0 < n := lt_of_lt_of_le (by positivity) hs.1
  refine weighted_drop (k := ((cost n + cost n : ℕ) : ℝ)) (by exact_mod_cast hn)
    (by exact_mod_cast hk) (by exact_mod_cast growth_cost hs) hx ?_
  have hl := Real.log_le_log (div_pos hp ha') ((div_le_iff₀ ha').2 hr)
  rw [Real.log_pow] at hl
  have hsub : Real.log ((P n : ℝ) / A.card) - Real.log ((P n : ℝ) / (A + T).card) =
      Real.log (((A + T).card : ℝ) / A.card) := by
    rw [Real.log_div hp.ne' ha'.ne', Real.log_div hp.ne' hb.ne', Real.log_div hb.ne' ha'.ne']
    ring
  rw [hsub]
  exact hl

end Route
