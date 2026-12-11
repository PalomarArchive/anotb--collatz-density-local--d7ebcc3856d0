module

public import Level.Route.MDefs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-! # A quadratic estimate for the two children of a binary cylinder -/

@[expose] public section
namespace Route.Moment
open Real

private lemma coefficient (t : ℝ) :
    2 * (1 + exp (-t)^2) * exp (-t^2/8)^2 ≤ (1 + exp (-t))^2 := by
  have he : (1 + exp (-t)^2) * exp (-t^2/8)^4 ≤ 2 * exp (-t) := by
    have h : 1 + exp (-t)^2 = 2 * exp (-t) * Real.cosh t := by
      rw [Real.cosh_eq]
      have hk : exp (-t) * exp t = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
      nlinarith only [hk]
    rw [h, mul_assoc]
    refine mul_le_of_le_one_right (by positivity) ?_
    calc
      _ ≤ exp (t^2/2) * exp (-t^2/8)^4 :=
        mul_le_mul_of_nonneg_right (Real.cosh_le_exp_half_sq t) (by positivity)
      _ = 1 := by rw [← exp_nat_mul, ← exp_add, show t^2/2 + (↑(4:ℕ):ℝ) * (-t^2/8) = 0 by ring,
                         exp_zero]
  have h' := mul_nonneg (show 0 ≤ 1 + exp (-t)^2 by positivity)
    (sq_nonneg (1 - exp (-t^2/8)^2))
  linarith only [he, h']

private lemma compare_pair (a b x u v l : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : 0 ≤ x) (hx' : x ≤ 1) (hu : a ≤ u) (hv : b ≤ v)
    (hxb : x * b ≤ u) (hxa : x * a ≤ v) (hc : 2 * (1 + x ^ 2) * l ^ 2 ≤ (1 + x) ^ 2) :
    sqrt ((a ^ 2 + b ^ 2) / 2) * l ≤ (u + v) / 2 := by
  let p := max a (x*b)
  let q := max b (x*a)
  have hap : a ≤ p := le_max_left _ _
  have hbq : b ≤ q := le_max_left _ _
  have scale (s : ℝ) (hs : 0 ≤ s) : x * (x*s) ≤ s :=
    (mul_le_of_le_one_left (mul_nonneg hx hs) hx').trans (mul_le_of_le_one_left hs hx')
  have hpq : x*q ≤ p := by
    unfold p q
    rw [mul_max_of_nonneg _ _ hx]
    exact max_le (le_max_right _ _) ((scale a ha).trans (le_max_left _ _))
  have hqp : x*p ≤ q := by
    unfold p q
    rw [mul_max_of_nonneg _ _ hx]
    exact max_le (le_max_right _ _) ((scale b hb).trans (le_max_left _ _))
  have hnorm : a^2 + b^2 ≤ p^2 + q^2 := by gcongr
  have hp : 0 ≤ p := ha.trans hap
  have hq : 0 ≤ q := hb.trans hbq
  have hmul := mul_le_mul_of_nonneg_right hc (show 0 ≤ p^2+q^2 by positivity)
  have hsq := mul_nonneg (sub_nonneg.mpr hpq) (sub_nonneg.mpr hqp)
  have hs : 2 * (p^2+q^2) * l^2 ≤ (p+q)^2 := by
    apply le_of_mul_le_mul_left _ (show 0 < 1+x^2 by positivity)
    linarith only [hmul, hsq]
  have hu' : p ≤ u := max_le hu hxb
  have hv' : q ≤ v := max_le hv hxa
  refine le_trans ?_ (div_le_div_of_nonneg_right (add_le_add hu' hv') (by norm_num) :
    (p+q)/2 ≤ (u+v)/2)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  linarith only [hs, mul_le_mul_of_nonneg_right hnorm (sq_nonneg l)]

/-- Matching a bit is free. Choosing the other bit pays one factor of exp(-t). -/
theorem pair (t a b U V : ℝ) (ht : 0 < t) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hau : a ≤ U) (hbu : exp (-t) * b ≤ U) (hbv : b ≤ V) (hav : exp (-t) * a ≤ V) :
    sqrt ((a ^ 2 + b ^ 2) / 2) * exp (-t ^ 2 / 8) ≤ (U + V) / 2 :=
  compare_pair a b (exp (-t)) U V _ ha hb (exp_pos _).le
    (Real.exp_le_one_iff.mpr (by linarith)) hau hbv hbu hav (coefficient t)

end Route.Moment
