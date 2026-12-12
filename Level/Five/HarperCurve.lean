module

public import Level.Five.HarperData

/-!
# The binomial polygon

We represent the polygon by a weighted sum of the functions x ↦ min(x,a).
The weights are the drops in successive slopes, hence nonnegative.
-/

@[expose] public section
namespace FourRoute.Harper
open Finset

/-- Slope on the interval from `ball m i` to `ball m (i+1)`. -/
noncomputable def rate (m r i : ℕ) : ℝ :=
  if i = 0 then ball m (r + 1) else (m.choose (i + r) : ℝ) / m.choose i

theorem rate_pos_index (m r : ℕ) {i : ℕ} (hi : 1 ≤ i) :
    rate m r i = (m.choose (i + r) : ℝ) / m.choose i :=
  ite_eq_right (by omega)

theorem rate_nonneg (m r i : ℕ) : 0 ≤ rate m r i := by
  unfold rate
  split <;> positivity

private theorem rate_vanish (m r i : ℕ) (hi : m < i) : rate m r i = 0 := by
  rw [rate_pos_index m r (by omega : 1 ≤ i), Nat.choose_eq_zero_of_lt hi, Nat.cast_zero, div_zero]

private theorem ratio_step (m r i : ℕ) :
    m.choose (i + 1 + r) * m.choose i ≤ m.choose (i + r) * m.choose (i + 1) := by
  rw [show i + 1 + r = i + r + 1 by omega]
  apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos (i + r))
  calc
    _ = m.choose (i + r) * (m - (i + r)) * m.choose i := by
      rw [Nat.mul_right_comm, Nat.choose_succ_right_eq]
    _ ≤ m.choose (i + r) * (m - i) * m.choose i :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
    _ = m.choose (i + r) * m.choose (i + 1) * (i + 1) := by
      rw [Nat.mul_assoc, Nat.mul_assoc, Nat.choose_succ_right_eq, Nat.mul_comm (m - i)]
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

private theorem ratio_mono (m r i : ℕ) :
    (m.choose (i + 1 + r) : ℝ) / m.choose (i + 1) ≤ (m.choose (i + r) : ℝ) / m.choose i := by
  by_cases hi : i + 1 ≤ m
  · have h1 : (0 : ℝ) < m.choose (i + 1) := by exact_mod_cast Nat.choose_pos hi
    have h0 : (0 : ℝ) < m.choose i := by exact_mod_cast Nat.choose_pos (show i ≤ m by omega)
    rw [div_le_div_iff₀ h1 h0]
    exact_mod_cast ratio_step m r i
  · rw [Nat.choose_eq_zero_of_lt (lt_of_not_ge hi), Nat.cast_zero, div_zero]
    positivity

theorem rate_first (m r : ℕ) : rate m r 1 ≤ (m.choose r : ℝ) := by
  rw [rate_pos_index m r le_rfl]
  simpa using ratio_mono m r 0

theorem rate_step (m r i : ℕ) : rate m r (i + 1) ≤ rate m r i := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · refine (rate_first m r).trans ?_
    rw [rate, ite_eq_left rfl, ball_next]
    exact Nat.cast_le.mpr (Nat.le_add_left _ _)
  · rw [rate_pos_index m r (Nat.succ_pos i), rate_pos_index m r hi]
    exact ratio_mono m r i

/-- The envelope for a neighborhood of radius r in dimension m. -/
noncomputable def curve (m r : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ range (m + 1), (rate m r i - rate m r (i + 1)) * min x (ball m (i + 1) : ℝ)

@[simp] theorem curve_zero (m r : ℕ) : curve m r 0 = 0 := by
  simp [curve]

theorem curve_mono (m r : ℕ) : Monotone (curve m r) := by
  intro a b hab
  exact sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (min_le_min_right _ hab) (sub_nonneg.mpr (rate_step m r i))

private theorem min_pair {a b u v : ℝ} (ha : a ≤ u) (hb : b ≤ a)
    (he : a + b = u + v) (z : ℝ) :
    min u z + min v z ≤ min a z + min b z := by
  by_cases hz : z ≤ b
  · rw [min_eq_right hz, min_eq_right (hz.trans hb)]
    exact add_le_add (min_le_right _ _) (min_le_right _ _)
  rw [min_eq_left (le_of_not_ge hz)]
  by_cases h : z ≤ a
  · rw [min_eq_right h]
    exact add_le_add (min_le_right _ _) ((min_le_left _ _).trans (by linarith))
  rw [min_eq_left (le_of_not_ge h), he]
  exact add_le_add (min_le_left _ _) (min_le_left _ _)

/-- Moving two arguments closer at fixed sum cannot decrease the total. -/
theorem curve_pair (m r : ℕ) {a b u v : ℝ} (ha : a ≤ u) (hb : b ≤ a)
    (he : a + b = u + v) :
    curve m r u + curve m r v ≤ curve m r a + curve m r b := by
  unfold curve
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_add, ← mul_add]
  exact mul_le_mul_of_nonneg_left (min_pair ha hb he _) (sub_nonneg.mpr (rate_step m r i))

/-- The secant in one interval has the prescribed slope. -/
theorem curve_diff (m r i : ℕ) {x y : ℝ} (hx : (ball m i : ℝ) ≤ x) (hxy : x ≤ y)
    (hy : y ≤ (ball m (i + 1) : ℝ)) :
    curve m r y - curve m r x = rate m r i * (y - x) := by
  let f := fun l => rate m r (max i l)
  have hlast : f (m + 1) = 0 := rate_vanish _ _ _ (by omega)
  have hfirst : f 0 = rate m r i := by simp [f]
  unfold curve
  rw [← sum_sub_distrib]
  calc
    _ = ∑ l ∈ range (m + 1), (f l - f (l + 1)) * (y - x) := by
      refine sum_congr rfl fun l _ => ?_
      rw [← mul_sub]
      by_cases h : i ≤ l
      · have hu := hy.trans (Nat.cast_le.mpr (ball_mono m (Nat.succ_le_succ h)))
        rw [min_eq_left hu, min_eq_left (hxy.trans hu)]
        simp only [f, max_eq_right h, max_eq_right (show i ≤ l + 1 by omega)]
      · have hu := (Nat.cast_le.mpr (ball_mono m (show l + 1 ≤ i by omega))).trans hx
        rw [min_eq_right hu, min_eq_right (hu.trans hxy)]
        simp only [f, max_eq_left (show l ≤ i by omega), max_eq_left (show l + 1 ≤ i by omega),
          sub_self, zero_mul, mul_zero]
    _ = _ := by rw [← sum_mul, sum_range_sub', hfirst, hlast, sub_zero]

@[simp] theorem curve_one (m r : ℕ) :
    curve m r 1 = (ball m (r + 1) : ℝ) := by
  have h := curve_diff m r 0 (x := 0) (y := 1) (by simp) zero_le_one (by simp)
  simpa [rate] using h

theorem rate_mul_choose (m r i : ℕ) (hi : 1 ≤ i) :
    rate m r i * m.choose i = (m.choose (i + r) : ℝ) := by
  by_cases h : i ≤ m
  · rw [rate_pos_index m r hi, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.choose_ne_zero h))]
  rw [rate_vanish _ _ _ (by omega), zero_mul, Nat.choose_eq_zero_of_lt (by omega),
    Nat.cast_zero]

theorem curve_vertex (m r i : ℕ) (hi : 1 ≤ i) :
    curve m r (ball m i) = (ball m (i + r) : ℝ) := by
  induction i, hi using Nat.le_induction with
  | base => rw [ball_one, Nat.cast_one, curve_one, Nat.add_comm 1 r]
  | succ i hi ih =>
    have h := curve_diff m r i le_rfl (Nat.cast_le.mpr (ball_mono m (Nat.le_succ i))) le_rfl
    rw [ih, ball_next, Nat.cast_add, add_sub_cancel_left, rate_mul_choose m r i hi] at h
    rw [show i + 1 + r = i + r + 1 by omega, ball_next m (i + r), Nat.cast_add, ball_next,
      Nat.cast_add]
    linarith only [h]

end FourRoute.Harper
end
