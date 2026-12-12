module

public import Level.Route.MDefs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# A variable power mean for the two children of a binary cylinder

For an inverse exponent ρ between zero and one, the cost per bit
in the logarithmic estimate is (1 − ρ)t²/(8ρ). The derivative
estimate for the logistic function is uniform in ρ.
-/

@[expose] public section
namespace FourRoute

open Real

private noncomputable def bias (t : ℝ) : ℝ := exp (-t) / (1 + exp (-t))

private noncomputable def logMean (t : ℝ) : ℝ := log ((1 + exp (-t)) / 2)

/-- The slope of the logistic function is never less than -1/4. -/
private theorem bias_mono : Monotone (fun t : ℝ => t / 4 + bias t) := by
  have hd (t : ℝ) : HasDerivAt (fun x : ℝ => x / 4 + bias x)
      (1 / 4 - exp (-t) / (1 + exp (-t)) ^ 2) t := by
    have he : HasDerivAt (fun x : ℝ => exp (-x)) (exp (-t) * (-1)) t :=
      (hasDerivAt_id' t).neg.exp
    apply (((hasDerivAt_id' t).div_const 4).add
      (he.div (he.const_add 1) (by positivity))).congr_deriv
    ring
  apply monotone_of_hasDerivAt_nonneg hd
  intro t
  change 0 ≤ 1 / 4 - exp (-t) / (1 + exp (-t)) ^ 2
  rw [sub_nonneg, div_le_iff₀ (by positivity)]
  linarith only [sq_nonneg (1 - exp (-t))]

private theorem logMean_deriv (t : ℝ) :
    HasDerivAt logMean (-bias t) t := by
  have he : HasDerivAt (fun x : ℝ => exp (-x)) (exp (-t) * (-1)) t :=
    (hasDerivAt_id' t).neg.exp
  apply (((he.const_add 1).div_const 2).log (by positivity)).congr_deriv
  unfold bias
  field_simp

/-- Compare the two log moments before exponentiating. -/
private theorem log_gap {ρ t : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ < 1) (ht : 0 ≤ t) :
    ρ * logMean (t * (1 / ρ)) - (1 - ρ) * t ^ 2 / (8 * ρ) ≤ logMean t := by
  let f (x : ℝ) := logMean x - ρ * logMean (x * (1 / ρ)) + (1 - ρ) * x ^ 2 / (8 * ρ)
  have hd (x : ℝ) :
      HasDerivAt f (-bias x + bias (x * (1 / ρ)) + (x * (1 / ρ) - x) / 4) x := by
    have hr := (logMean_deriv (x * (1 / ρ))).comp x ((hasDerivAt_id' x).mul_const (1 / ρ))
    apply (((logMean_deriv x).sub (hr.const_mul ρ)).add
      ((((hasDerivAt_id' x).pow 2).const_mul (1 - ρ)).div_const (8 * ρ))).congr_deriv
    norm_num
    field_simp
    ring
  have hf : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    have hx0 : 0 ≤ x := interior_subset hx
    have hp : 1 ≤ 1 / ρ := (le_div_iff₀ hρ).mpr (by linarith)
    have hh := bias_mono (le_mul_of_one_le_right hx0 hp)
    rw [(hd x).deriv]
    dsimp only at hh
    linarith only [hh]
  have h := hf (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  have hz : f 0 = 0 := by norm_num [f, logMean]
  rw [hz] at h
  unfold f at h
  linarith only [h]

private theorem coefficient {ρ t : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ < 1) (ht : 0 ≤ t) :
    ((1 + exp (-t) ^ (1 / ρ)) / 2) ^ ρ * exp (-((1 - ρ) * t ^ 2 / (8 * ρ)))
      ≤ (1 + exp (-t)) / 2 := by
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) (by positivity), log_rpow (by positivity), log_exp,
    ← Real.exp_mul, neg_mul, ← sub_eq_add_neg]
  exact log_gap hρ hρ₁ ht

/-- Of pairs of fixed sum with ratio in [x,1/x], an endpoint has maximal p-moment. -/
private theorem convex_pair {p x u v w : ℝ} (hp : 1 ≤ p) (hx : 0 ≤ x) (hw : 0 ≤ w)
    (hs : u + v = (1 + x) * w) (hl : x * w ≤ u) (hh : u ≤ w) :
    u ^ p + v ^ p ≤
      (1 + x ^ p) * w ^ p := by
  have hsum : u + v = w + x * w := by rw [hs]; ring
  rw [add_mul, one_mul, ← Real.mul_rpow hx hw]
  rcases (hl.trans hh).eq_or_lt with he | he
  · have eu : u = w := by linarith
    have ev : v = x * w := by linarith
    rw [eu, ev]
  let a := (u - x * w) / (w - x * w)
  have hd := sub_pos.mpr he
  have h0 : 0 ≤ a := div_nonneg (sub_nonneg.mpr hl) hd.le
  have h1 : a ≤ 1 := (div_le_one hd).mpr (by linarith)
  have ha : a * (w - x * w) = u - x * w := div_mul_cancel₀ _ hd.ne'
  have hu : a * w + (1 - a) * (x * w) = u := by linarith only [ha]
  have hv : a * (x * w) + (1 - a) * w = v := by linarith only [ha, hsum]
  have hc := convexOn_rpow hp
  have hwi : w ∈ Set.Ici (0 : ℝ) := hw
  have hxi : x * w ∈ Set.Ici (0 : ℝ) := mul_nonneg hx hw
  have hU := hc.2 hwi hxi h0 (sub_nonneg.mpr h1) (by ring)
  have hV := hc.2 hxi hwi h0 (sub_nonneg.mpr h1) (by ring)
  simp only [smul_eq_mul, hu, hv] at hU hV
  linarith only [hU, hV]

/-- Matching a bit is free. The other bit incurs one mark of price t. -/
theorem price_pair (ρ t a b U V : ℝ) (hρ : 0 < ρ) (hρ₁ : ρ < 1)
    (ht : 0 ≤ t) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hau : a ≤ U) (hbu : exp (-t) * b ≤ U) (hbv : b ≤ V) (hav : exp (-t) * a ≤ V) :
    ((a ^ (1 / ρ) + b ^ (1 / ρ)) / 2) ^ ρ * exp (-((1 - ρ) * t ^ 2 / (8 * ρ)))
      ≤ (U + V) / 2 := by
  let x := exp (-t)
  let u := max a (x * b)
  let v := max b (x * a)
  have hx : 0 ≤ x := (exp_pos _).le
  have hx' : x ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have hu : a ≤ u := le_max_left _ _
  have hv : b ≤ v := le_max_left _ _
  have hu0 := ha.trans hu
  have hv0 := hb.trans hv
  have scale (s : ℝ) (hs : 0 ≤ s) : x * (x * s) ≤ s :=
    (mul_le_of_le_one_left (mul_nonneg hx hs) hx').trans (mul_le_of_le_one_left hs hx')
  have huv : x * v ≤ u := by
    unfold u v
    rw [mul_max_of_nonneg _ _ hx]
    exact max_le (le_max_right _ _) ((scale a ha).trans (le_max_left _ _))
  have hvu : x * u ≤ v := by
    unfold u v
    rw [mul_max_of_nonneg _ _ hx]
    exact max_le (le_max_right _ _) ((scale b hb).trans (le_max_left _ _))
  let w := (u + v) / (1 + x)
  have hw : 0 ≤ w := by unfold w; positivity
  have hs : u + v = (1 + x) * w := (mul_div_cancel₀ _ (by positivity : 1 + x ≠ 0)).symm
  have hlo : x * w ≤ u := by
    unfold w
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith only [huv]
  have hhi : u ≤ w := by
    unfold w
    rw [le_div_iff₀ (by positivity)]
    linarith only [hvu]
  have hp : 1 ≤ 1 / ρ := (le_div_iff₀ hρ).mpr (by linarith)
  have hp₀ : 0 ≤ 1 / ρ := by positivity
  have hmax := convex_pair hp hx hw hs hlo hhi
  have hsum := (add_le_add (rpow_le_rpow ha hu hp₀)
    (rpow_le_rpow hb hv hp₀)).trans hmax
  have hpow := Real.rpow_le_rpow (by positivity)
    (div_le_div_of_nonneg_right hsum (by norm_num : (0 : ℝ) ≤ 2)) hρ.le
  rw [mul_comm _ (w ^ (1 / ρ)), mul_div_assoc, Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul hw, show (1 / ρ) * ρ = 1 by field_simp, Real.rpow_one] at hpow
  apply (mul_le_mul_of_nonneg_right hpow (exp_pos _).le).trans
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left (coefficient hρ hρ₁ ht) hw).trans ?_
  have hUV : u + v ≤ U + V := add_le_add (max_le hau hbu) (max_le hbv hav)
  change w * ((1 + x) / 2) ≤ _
  rw [← mul_div_assoc, mul_comm w, ← hs]
  exact div_le_div_of_nonneg_right hUV (by norm_num)

end FourRoute
end
