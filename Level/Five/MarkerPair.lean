module

public import Level.Five.LatePair
public import Level.Five.MarkedBandDefs

/-!
# Projecting a count marker

The marked sum is positive. Completing the block without any
count restrictions can therefore only raise its projection.
-/

@[expose] public section

namespace CollatzLocal.Five
open Finset CollatzPosDens CollatzPosDens.Level.FixedTime

variable {k q N L t j : ℕ} {V W : Finset BWord} {F : ℕ → ℝ}

theorem weigh_const_mul (t : ℕ) (W : Finset BWord) (c : ℝ) (f : ResidueGroup N → ℝ) :
    weigh t W (fun y => c * f y) = c * weigh t W f := by
  rw [weigh, weigh, mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem singleton_mass {w : BWord} (h : ones w ≤ N) (u : BWord) (t : ℕ) :
    rawTerm t u * bT N 0 w (fun _ => 1) ((bsrc u t).num : ResidueGroup N) =
      rawTerm t (u ++ w) := by
  have hc : ∀ v ∈ ({w} : Finset BWord), ones v ≤ N := by simpa using h
  simpa only [groupMass, sum_singleton] using weigh_word t u hc

noncomputable def markedMass (N : ℕ) (V : Finset BWord) (F : ℕ → ℝ)
    (y : ResidueGroup N) : ℝ :=
  ∑ v ∈ V, F (ones v) * bT N 0 v (fun _ => 1) y

theorem markedMass_proj (hq : ∀ v ∈ V, ones v ≤ q) (F : ℕ → ℝ) (N : ℕ) :
    proj q (markedMass N V F) = markedMass N V F := by
  unfold markedMass
  rw [proj_sum q V (fun v y => F (ones v) * bT N 0 v (fun _ => 1) y)]
  funext y
  refine sum_congr rfl fun w hw => ?_
  rw [proj_const_mul, proj_bT_of_le (show 0 + ones w ≤ q by rw [zero_add]; exact hq w hw)]

theorem markedMass_upper (hV : V ⊆ allWords L)
    (hF : ∀ d, 0 ≤ F d) (y : ResidueGroup N) : markedMass N V F y ≤ markedBits N L F y := by
  unfold markedMass markedBits
  refine (sum_le_sum_of_subset_of_nonneg hV
    (fun _ _ _ => mul_nonneg (hF _) (bT_nonneg (fun _ => zero_le_one) y))).trans ?_
  exact sum_le_sum fun _ _ => (mul_comm _ _).le

open LateMoment LateSchedule LatePrices

theorem marked_le_proj (t j : ℕ) (hV : V ⊆ allWords L)
    (hq : ∀ v ∈ V, ones v ≤ q) (hn : q ≤ N) (hF : ∀ d, 0 ≤ F d) :
    marked t j V F ≤ weigh t (parents j) (proj q (markedBits N L F)) := by
  have he : marked t j V F = weigh t (parents j) (markedMass N V F) := by
    unfold marked weigh markedMass
    refine sum_congr rfl fun u _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun v hv => ?_
    rw [mul_left_comm (rawTerm t u), singleton_mass ((hq _ hv).trans hn), mul_comm]
  rw [he, ← markedMass_proj hq F N]
  exact weigh_mono (proj_mono q (markedMass_upper hV hF))

theorem error_weigh {R : ResidueGroup N → ℝ} (hR : ∀ y, 0 ≤ R y) (hk : k ≤ N)
    (ht : 1 ≤ t) (hw : W ⊆ parents j) (hks : (k : ℝ) ≤ 0.1275 * lateLength j) :
    weigh t W (proj k R) ≤ K j * residueAvg N R := by
  have hs := LatePair.spaced ht hw hks
  have he := hs.abs_le (through_fixed hk (proj_idem k R))
  have hpos := proj_nonneg k hR
  simp only [abs_of_nonneg (hpos _), residueAvg_proj] at he
  exact (le_abs_self _).trans he

theorem weigh_projection_upper {f g R : ResidueGroup N → ℝ} {c : ℝ}
    (hR : ∀ y, 0 ≤ R y)
    (h : ∀ y, proj k f y ≤ c * proj k g y + R y) (hk : k ≤ N)
    (ht : 1 ≤ t) (hw : W ⊆ parents j) (hks : (k : ℝ) ≤ 0.1275 * lateLength j) :
    weigh t W (proj k f) ≤ c * weigh t W (proj k g) + K j * residueAvg N R := by
  have he := proj_mono k h
  rw [proj_idem, proj_add, proj_const_mul, proj_idem] at he
  have hh := weigh_mono (t := t) (W := W) he
  rw [weigh_add, weigh_const_mul] at hh
  exact hh.trans (add_le_add le_rfl (error_weigh hR hk ht hw hks))

end CollatzLocal.Five
end
