module

public import Level.Five.VisitFutureStep

/-!
# Two bounds on the expected number of visits

At a completed letter the current visit is eligible. While waiting for
the next one it is ineligible. Two capped exponentials close the binary
recursion, with a gap of at least one throughout the visit window.
-/

@[expose] public section
namespace CollatzLocal.Five.VisitFuture
open Finset CollatzPosDens.Level.FixedTime

noncomputable def tilt (x : ℝ) : ℝ := (3 / 2 : ℝ) ^ (-x)

noncomputable def atStop (x : ℝ) : ℝ := min 32 (32 * tilt x)

noncomputable def waiting (x : ℝ) : ℝ := min 32 (61 / 2 * tilt x)

private theorem tilt_pos (x : ℝ) : 0 < tilt x :=
  Real.rpow_pos_of_pos (by norm_num) _

theorem waiting_nonneg (x : ℝ) : 0 ≤ waiting x :=
  le_min (by norm_num) (mul_nonneg (by norm_num) (tilt_pos x).le)

theorem atStop_le (x : ℝ) : atStop x ≤ 32 := min_le_left _ _

theorem waiting_le (x : ℝ) : waiting x ≤ atStop x :=
  min_le_min le_rfl (mul_le_mul_of_nonneg_right (by norm_num) (tilt_pos x).le)

theorem visit {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    1 + waiting x ≤ atStop x := by
  have hu : tilt x ≤ 1 := by
    unfold tilt
    exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
  have hl : 2 / 3 ≤ tilt x := by
    calc
      _ = (3 / 2 : ℝ) ^ (-(1 : ℝ)) := by rw [Real.rpow_neg_one]; norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg hx')
  have hw : waiting x ≤ 61 / 2 * tilt x := min_le_right _ _
  apply le_min <;> linarith only [hu, hl, hw]

private theorem shift_bound : (3 / 2 : ℝ) ^ L3 ≤ 61 / 32 := by
  have h : L3 ≤ 27 / 17 := by
    have hc := clockGamma_bounds.1
    unfold clockGamma at hc
    linarith
  refine (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3 / 2) h).trans ?_
  apply le_of_pow_le_pow_left₀ (n := 17) (by decide) (by norm_num)
  rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 3 / 2),
    show (27 / 17 : ℝ) * ((17 : ℕ) : ℝ) = ((27 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast]
  norm_num

private theorem tilt_add (x : ℝ) : tilt (x + 1) = tilt x * (2 / 3) := by
  unfold tilt
  rw [neg_add, Real.rpow_add (by norm_num : (0 : ℝ) < 3 / 2), Real.rpow_neg_one]
  norm_num

private theorem tilt_shift (x : ℝ) :
    tilt (x + 1 - L3) ≤ tilt x * (2 / 3) * (61 / 32) := by
  have he : tilt (x + 1 - L3) = tilt (x + 1) * (3 / 2 : ℝ) ^ L3 := by
    unfold tilt
    rw [show -(x + 1 - L3) = -(x + 1) + L3 by ring,
      Real.rpow_add (by norm_num : (0 : ℝ) < 3 / 2)]
  rw [he, ← tilt_add]
  exact mul_le_mul_of_nonneg_left shift_bound (tilt_pos _).le

theorem step (x : ℝ) : waiting (x + 1) + atStop (x + 1 - L3) ≤ 2 * waiting x := by
  apply (div_le_iff₀' (by norm_num : (0 : ℝ) < 2)).mp
  refine le_min ?_ ?_
  · have hw : waiting (x + 1) ≤ 32 := min_le_left _ _
    linarith only [hw, atStop_le (x + 1 - L3)]
  · have hw : waiting (x + 1) ≤ 61 / 2 * tilt (x + 1) := min_le_right _ _
    have hf : atStop (x + 1 - L3) ≤ 32 * tilt (x + 1 - L3) := min_le_right _ _
    rw [tilt_add] at hw
    linarith only [hw, hf, tilt_shift x]

noncomputable def delta (ℓ : ℝ) (a T : ℕ) : ℝ := (T : ℝ) - L3 * a - ℓ

private theorem log_nonneg : 0 ≤ L3 := Real.logb_nonneg (by norm_num) (by norm_num)

theorem lateB_mono (ℓ : ℝ) : Monotone (lateB ℓ) := by
  intro i j hij
  exact Nat.ceil_mono (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hij) log_nonneg))

theorem delta_visit {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (a : ℕ) :
    0 ≤ delta ℓ a (lateB ℓ a) ∧ delta ℓ a (lateB ℓ a) < 1 := by
  have hp : 0 ≤ ℓ + L3 * a := add_nonneg hℓ (mul_nonneg log_nonneg (Nat.cast_nonneg _))
  have hl : ℓ + L3 * a ≤ (lateB ℓ a : ℝ) := Nat.le_ceil _
  have hu : (lateB ℓ a : ℝ) < ℓ + L3 * a + 1 := Nat.ceil_lt_add_one hp
  unfold delta
  constructor <;> linarith only [hl, hu]

/-- At a completed letter, add the current visit to the strict future. -/
theorem include_self {ℓ : ℝ} (hℓ : 0 ≤ ℓ) {a T h : ℕ}
    (hw : ∑ d ∈ Icc (a + 1) h, reachProb ℓ a T d ≤ waiting (delta ℓ a T)) :
    ∑ d ∈ Icc a h, reachProb ℓ a T d ≤ atStop (delta ℓ a T) := by
  have hsub : Icc a h ⊆ insert a (Icc (a + 1) h) := by
    intro i hi
    simp only [mem_Icc, mem_insert] at hi ⊢
    omega
  refine (sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ => reachProb_nonneg ℓ a T d)).trans ?_
  rw [sum_insert (by simp), reachProb_self]
  split
  · next he =>
    subst T
    obtain ⟨hl, hu⟩ := delta_visit hℓ a
    exact (add_le_add le_rfl hw).trans (visit hl hu.le)
  · rw [zero_add]
    exact hw.trans (waiting_le _)

end CollatzLocal.Five.VisitFuture
end
