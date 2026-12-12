module

public import Level.Five.HarperCurve

/-!
# Interpolation on one Harper segment

The parameter t is the fraction of one binomial layer taken. Applying
the polygon shifts the layer index by the number of marks, preserving t.
-/

@[expose] public section
namespace FourRoute.Harper

noncomputable def point (m i : ℕ) (t : ℝ) : ℝ :=
  (1 - t) * ball m i + t * ball m (i + 1)

theorem point_eq (m i : ℕ) (t : ℝ) :
    point m i t = (ball m i : ℝ) + t * m.choose i := by
  rw [point, ball_next, Nat.cast_add]
  ring

theorem point_lo (m i : ℕ) {t : ℝ} (ht : 0 ≤ t) : (ball m i : ℝ) ≤ point m i t := by
  rw [point_eq]
  exact le_add_of_nonneg_right (by positivity)

theorem point_hi (m i : ℕ) {t : ℝ} (ht : t ≤ 1) :
    point m i t ≤ (ball m (i + 1) : ℝ) := by
  rw [point_eq, ball_next, Nat.cast_add]
  exact add_le_add_right (mul_le_of_le_one_left (by positivity) ht) _

theorem point_succ (m i : ℕ) (t : ℝ) :
    point (m + 1) (i + 1) t = point m (i + 1) t + point m i t := by
  simp only [point, ball_succ, Nat.cast_add]
  ring

theorem curve_point (m r i : ℕ) {t : ℝ} (hi : 1 ≤ i) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    curve m r (point m i t) = point m (i + r) t := by
  have h := curve_diff m r i le_rfl (point_lo m i ht) (point_hi m i ht')
  rw [curve_vertex m r i hi, point_eq, add_sub_cancel_left, mul_left_comm,
    rate_mul_choose m r i hi] at h
  rw [point_eq, point_eq]
  linarith only [h]

/-- Every real abscissa from one to the full volume belongs to one of
the segments between successive nonzero vertices. -/
theorem point_exists_real {m : ℕ} {x : ℝ} (hm : 1 ≤ m) (hx : 1 ≤ x) (hx' : x ≤ 2 ^ m) :
    ∃ i : ℕ, 1 ≤ i ∧ i ≤ m ∧ ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ x = point m i t := by
  have hfull : x ≤ ball m (m + 1) := by rw [ball_full, Nat.cast_pow, Nat.cast_ofNat]; exact hx'
  have hex : ∃ i : ℕ, 1 ≤ i ∧ x ≤ ball m (i + 1) := ⟨m, hm, hfull⟩
  let i := Nat.find hex
  have hi : 1 ≤ i := (Nat.find_spec hex).1
  have him : i ≤ m := Nat.find_min' hex ⟨hm, hfull⟩
  have hlo : (ball m i : ℝ) ≤ x := by
    by_cases he : i = 1
    · rwa [he, ball_one, Nat.cast_one]
    have hmin := Nat.find_min hex (show i - 1 < i by omega)
    rw [show i - 1 + 1 = i by omega] at hmin
    exact (lt_of_not_ge fun h => hmin ⟨by omega, h⟩).le
  have hhi : x ≤ ball m (i + 1) := (Nat.find_spec hex).2
  rw [ball_next, Nat.cast_add] at hhi
  have hc : (0 : ℝ) < m.choose i := by exact_mod_cast Nat.choose_pos him
  refine ⟨i, hi, him, (x - ball m i) / m.choose i,
    div_nonneg (sub_nonneg.mpr hlo) hc.le, ?_, ?_⟩
  · rw [div_le_one hc]
    linarith only [hhi]
  · rw [point_eq, div_mul_cancel₀ _ hc.ne']
    ring

theorem point_exists {m a : ℕ} (hm : 1 ≤ m) (ha : 1 ≤ a) (ha' : a ≤ 2 ^ m) :
    ∃ i : ℕ, 1 ≤ i ∧ i ≤ m ∧ ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ (a : ℝ) = point m i t :=
  point_exists_real hm (by exact_mod_cast ha) (by exact_mod_cast ha')

theorem curve_no_marks {m a : ℕ} (ha : a ≤ 2 ^ m) : curve m 0 a = a := by
  rcases Nat.eq_zero_or_pos a with rfl | ha'
  · simp
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have h1 : a = 1 := by norm_num at ha; omega
    simp [h1]
  obtain ⟨i, hi, -, t, ht, ht', he⟩ := point_exists hm ha' ha
  rw [he, curve_point m 0 i hi ht ht', Nat.add_zero]

end FourRoute.Harper
end
