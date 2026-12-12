module

public import Level.Five.VisitPairCount
public import Level.Five.HeadCutVisitBand
public import Level.Five.LateMoment

/-!
# Summing terminal visits over parent counts

The target level depends on the count of the parent. Group the
parents by count, apply the terminal comparison separately to each
class and sum the common low-frequency reference exactly once.
Cauchy–Schwarz charges the square-root terms to the total parent mass.
-/

@[expose] public section
namespace CollatzLocal.Five.VisitPair

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime
open LateSchedule LatePrices LateMoment

variable {j t N : ℕ} {W : Finset BWord}

/-- Only occupied counts enter the cardinality bound. -/
theorem sum_countLoss {I : Finset ℕ} {a : ℕ → ℝ} {M : ℝ}
    (ha : ∀ d ∈ I, 0 ≤ a d) (hm : ∑ d ∈ I, a d ≤ M) (hw : 0.751 * (I.card : ℝ) ≤ K j) :
    ∑ d ∈ I, countLoss j (a d) ≤ losses j M := by
  have hroot : (∑ d ∈ I, Real.sqrt 0.751 * Real.sqrt (a d)) ≤ Real.sqrt (K j * M) := by
    apply Real.le_sqrt_of_sq_le
    have hc := sum_mul_sq_le_sq_mul_sq I (fun _ => Real.sqrt 0.751) (fun d => Real.sqrt (a d))
    have he : (∑ d ∈ I, Real.sqrt (a d) ^ 2) = ∑ d ∈ I, a d :=
      sum_congr rfl fun d hd => Real.sq_sqrt (ha d hd)
    rw [he, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 0.751), sum_const, nsmul_eq_mul,
      mul_comm (I.card : ℝ)] at hc
    exact hc.trans (mul_le_mul hw hm (sum_nonneg ha) (K_pos j).le)
  have h₁ := mul_le_mul_of_nonneg_left hroot
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 32) (g_nonneg j (kT j)))
  have h₂ := mul_le_mul_of_nonneg_right hw
    (show 0 ≤ 3 * (lateLength j : ℝ) ^ (-1.9 : ℝ) + 33 * h (kT j) by
      have := h_nonneg (kT j)
      positivity)
  unfold countLoss losses
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  linarith only [h₁, h₂]

/-- Each occupied count can have its own target in the terminal window. -/
theorem with_targets (ht : 1 ≤ t) (hw : W ⊆ parents j) {ell : ℕ → ℝ}
    (hL : ∀ d ∈ W.image ones, LateTarget (lateLength j) (ell d)) :
    0.49 * weigh t W (proj (kT j) (bits (lateLength j) (lateLength j))) -
      losses j (masses t j) ≤
      ∑ u ∈ W, ∑ v ∈ visits (lateLength j) (ell (ones u)), rawTerm t (u ++ v) := by
  let I := W.image ones
  let C (d : ℕ) := W.filter fun u => ones u = d
  let a (d : ℕ) := ∑ u ∈ C d, rawTerm t u
  let P := proj (kT j) (bits (lateLength j) (lateLength j))
  let G (u : BWord) := ∑ v ∈ visits (lateLength j) (ell (ones u)), rawTerm t (u ++ v)
  have grouped (f : BWord → ℝ) : (∑ d ∈ I, ∑ u ∈ C d, f u) = ∑ u ∈ W, f u :=
    sum_fiberwise_of_maps_to (g := ones) (fun _ hu => mem_image_of_mem _ hu) f
  have hwgt : (∑ d ∈ I, weigh t (C d) P) = weigh t W P :=
    grouped (fun u => rawTerm t u * P ((bsrc u t).num : ResidueGroup (lateLength j)))
  have hm : (∑ d ∈ I, a d) ≤ masses t j :=
    (grouped (fun u => rawTerm t u)).trans_le
      (sum_le_sum_of_subset_of_nonneg hw (fun _ _ _ => rawTerm_nonneg _ _))
  have hloss : (∑ d ∈ I, countLoss j (a d)) ≤ losses j (masses t j) :=
    sum_countLoss (fun _ _ => sum_nonneg fun _ _ => rawTerm_nonneg _ _) hm (family_width hw)
  have piece (d : ℕ) (hd : d ∈ I) :
      0.49 * weigh t (C d) P - countLoss j (a d) ≤ ∑ u ∈ C d, G u := by
    have hsub : C d ⊆ parents j := (filter_subset _ _).trans hw
    have hfix : ∀ u ∈ C d, ones u = d := fun _ hu => (mem_filter.mp hu).2
    have he := hL d hd
    refine (one_count ht hsub hfix he he.visit_high).trans_eq ?_
    refine sum_congr rfl fun u hu => ?_
    unfold G
    rw [hfix u hu]
  have hs := sum_le_sum piece
  rw [sum_sub_distrib, ← mul_sum, hwgt, grouped G] at hs
  exact (sub_le_sub_left hloss _).trans hs

/-- The parent count window supplies the level hypothesis for every count. -/
theorem bound (ht : 1 ≤ t) (hw : W ⊆ parents j)
    (hL : 0.2243 * (lateLength j : ℝ) ≤ clockLevel N t)
    (hU : clockLevel N t ≤ 0.2517 * lateLength j) :
    0.49 * weigh t W (proj (kT j) (bits (lateLength j) (lateLength j))) -
      losses j (masses t j) ≤
      ∑ u ∈ W, ∑ v ∈ visits (lateLength j) (lateEll N t (lateLength j) (ones u)),
        rawTerm t (u ++ v) := by
  refine with_targets ht hw (ell := lateEll N t (lateLength j)) ?_
  intro d hd
  obtain ⟨u, hu, rfl⟩ := mem_image.mp hd
  exact lateTarget_of_count (length_min j) hL hU (family_shape (hw hu)).2.1

theorem retained_bound (ht : 1 ≤ t)
    (hL : 0.2243 * (lateLength j : ℝ) ≤ clockLevel N t)
    (hU : clockLevel N t ≤ 0.2517 * lateLength j) :
    0.49 * weigh t (retained j) (proj (kT j) (bits (lateLength j) (lateLength j))) -
      losses j (masses t j) ≤
      ∑ u ∈ retained j, ∑ v ∈ visits (lateLength j) (lateEll N t (lateLength j) (ones u)),
        rawTerm t (u ++ v) :=
  bound ht (retained_subset j) hL hU

/-- The one-block comparison is the only additional input for the scalar price. -/
theorem retained_visit (ht : 1 ≤ t)
    (hL : 0.2243 * (lateLength j : ℝ) ≤ clockLevel N t)
    (hU : clockLevel N t ≤ 0.2517 * lateLength j)
    (hp : retainedMass t j - D j (masses t j) (kT j) ≤
      weigh t (retained j) (proj (kT j) (bits (lateLength j) (lateLength j)))) :
    visit j (masses t j) (retainedMass t j) ≤
      ∑ u ∈ retained j, ∑ v ∈ visits (lateLength j) (lateEll N t (lateLength j) (ones u)),
        rawTerm t (u ++ v) := by
  unfold visit
  exact (sub_le_sub (mul_le_mul_of_nonneg_left hp (by norm_num)) le_rfl).trans
    (retained_bound ht hL hU)

end CollatzLocal.Five.VisitPair
end
