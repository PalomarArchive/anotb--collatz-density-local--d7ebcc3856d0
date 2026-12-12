module

public import Level.Route.MDefs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # A 5/4-power mean for the two children of a binary cylinder -/

@[expose] public section
namespace NineRoute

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
private theorem log_gap {t : ℝ} (ht : 0 ≤ t) :
    (4 / 5 : ℝ) * logMean (t * (5 / 4)) - t ^ 2 / 32 ≤ logMean t := by
  let f (x : ℝ) := logMean x - (4 / 5) * logMean (x * (5 / 4)) + x ^ 2 / 32
  have hd (x : ℝ) : HasDerivAt f (-bias x + bias (x * (5 / 4)) + x / 16) x := by
    have hr := (logMean_deriv (x * (5 / 4))).comp x ((hasDerivAt_id' x).mul_const (5 / 4))
    apply (((logMean_deriv x).sub (hr.const_mul (4 / 5))).add
      (((hasDerivAt_id' x).pow 2).div_const 32)).congr_deriv
    norm_num
    ring
  have hf : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    have hx0 : 0 ≤ x := interior_subset hx
    have hh := bias_mono (show x ≤ x * (5 / 4) by linarith)
    rw [(hd x).deriv]
    dsimp only at hh
    linarith only [hh]
  have h := hf (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  have hz : f 0 = 0 := by norm_num [f, logMean]
  rw [hz] at h
  unfold f at h
  linarith only [h]

private theorem coefficient {t : ℝ} (ht : 0 ≤ t) :
    ((1 + exp (-t) ^ (5 / 4 : ℝ)) / 2) ^ (4 / 5 : ℝ) * exp (-t ^ 2 / 32)
      ≤ (1 + exp (-t)) / 2 := by
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) (by positivity), log_rpow (by positivity), log_exp,
    ← Real.exp_mul, neg_mul, neg_div, ← sub_eq_add_neg]
  exact log_gap ht

/-- Of pairs of fixed sum with ratio in [x,1/x], an endpoint has maximal p-moment. -/
private theorem convex_pair {x u v w : ℝ} (hx : 0 ≤ x) (hw : 0 ≤ w)
    (hs : u + v = (1 + x) * w) (hl : x * w ≤ u) (hh : u ≤ w) :
    u ^ (5 / 4 : ℝ) + v ^ (5 / 4 : ℝ) ≤
      (1 + x ^ (5 / 4 : ℝ)) * w ^ (5 / 4 : ℝ) := by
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
  have hc := convexOn_rpow (by norm_num : (1 : ℝ) ≤ 5 / 4)
  have hwi : w ∈ Set.Ici (0 : ℝ) := hw
  have hxi : x * w ∈ Set.Ici (0 : ℝ) := mul_nonneg hx hw
  have hU := hc.2 hwi hxi h0 (sub_nonneg.mpr h1) (by ring)
  have hV := hc.2 hxi hwi h0 (sub_nonneg.mpr h1) (by ring)
  simp only [smul_eq_mul, hu, hv] at hU hV
  linarith only [hU, hV]

/-- Matching a bit is free. The other bit incurs one mark of price t. -/
theorem pair (t a b U V : ℝ) (ht : 0 < t) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hau : a ≤ U) (hbu : exp (-t) * b ≤ U) (hbv : b ≤ V) (hav : exp (-t) * a ≤ V) :
    ((a ^ (5 / 4 : ℝ) + b ^ (5 / 4 : ℝ)) / 2) ^ (4 / 5 : ℝ) * exp (-t ^ 2 / 32)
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
  have hmax := convex_pair hx hw hs hlo hhi
  have hsum := (add_le_add (rpow_le_rpow ha hu (by norm_num : (0 : ℝ) ≤ 5 / 4))
    (rpow_le_rpow hb hv (by norm_num : (0 : ℝ) ≤ 5 / 4))).trans hmax
  have hpow := Real.rpow_le_rpow (by positivity)
    (div_le_div_of_nonneg_right hsum (by norm_num : (0 : ℝ) ≤ 2)) (by norm_num : (0 : ℝ) ≤ 4 / 5)
  rw [mul_comm _ (w ^ (5 / 4 : ℝ)), mul_div_assoc, Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul hw, show (5 / 4 : ℝ) * (4 / 5) = 1 by norm_num, Real.rpow_one] at hpow
  apply (mul_le_mul_of_nonneg_right hpow (exp_pos _).le).trans
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left (coefficient ht.le) hw).trans ?_
  have hUV : u + v ≤ U + V := add_le_add (max_le hau hbu) (max_le hbv hav)
  change w * ((1 + x) / 2) ≤ _
  rw [← mul_div_assoc, mul_comm w, ← hs]
  exact div_le_div_of_nonneg_right hUV (by norm_num)

end NineRoute
