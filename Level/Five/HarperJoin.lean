module

public import Level.Five.HarperPoint

/-!
# Joining the two low-bit slices

Split the input volume between adjacent binomial layers in the smaller
cube using the same interpolation parameter. A more unequal actual split
uses the marked branch. A more equal split uses concavity, except on the
first segment where the nonempty smaller slice has at least one point.
-/

@[expose] public section
namespace FourRoute.Harper

private theorem point_zero (m : ℕ) (t : ℝ) : point m 0 t = t := by
  simp [point_eq]

private theorem curve_join_point (m r i : ℕ) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    curve (m + 1) (r + 1) (point (m + 1) (i + 1) t) =
      curve m (r + 1) (point m (i + 1) t) + curve m r (point m (i + 1) t) := by
  rw [curve_point _ _ _ (Nat.succ_pos i) ht ht', curve_point _ _ _ (Nat.succ_pos i) ht ht',
    curve_point _ _ _ (Nat.succ_pos i) ht ht', show i + 1 + (r + 1) = i + 1 + r + 1 by omega,
    point_succ]

private theorem first_segment (m r : ℕ) {a b t : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hb : 1 ≤ b) (hba : b ≤ a) (ha : a ≤ point m 1 t)
    (hs : a + b = point m 1 t + t) :
    curve m (r + 1) (point m 1 t) + curve m r (point m 1 t) ≤
      curve m (r + 1) a + curve m (r + 1) b := by
  have hlo : (ball m 1 : ℝ) ≤ b := by simpa using hb
  have hhi := point_hi m 1 ht'
  have da := curve_diff m (r + 1) 1 (hlo.trans hba) ha hhi
  have db := curve_diff m (r + 1) 1 le_rfl hlo ((hba.trans ha).trans hhi)
  rw [ball_one, Nat.cast_one] at db
  have hgap : curve m (r + 1) 1 - curve m r (point m 1 t) =
      (1 - t) * (m.choose (r + 1) : ℝ) := by
    rw [curve_one, curve_point _ _ _ le_rfl ht ht', point_eq, Nat.add_comm 1 r,
      ball_next m (r + 1), Nat.cast_add]
    ring
  have hmul := mul_le_mul_of_nonneg_left (rate_first m (r + 1)) (sub_nonneg.mpr ht')
  have he := congrArg (fun x : ℝ => rate m (r + 1) 1 * x) hs
  linarith only [da, db, hgap, hmul, he]

/-- The larger of the two input slices has size a. Its unmarked and
marked destinations go to opposite output slices. -/
theorem curve_join (m r a b : ℕ) (hba : b ≤ a) (ha : a ≤ 2 ^ m) :
    curve (m + 1) (r + 1) ((a : ℝ) + b) ≤
      curve m (r + 1) a + max (curve m (r + 1) b) (curve m r a) := by
  by_cases hempty : a + b = 0
  · rw [show a = 0 by omega, show b = 0 by omega]
    simp
  have htotal : a + b ≤ 2 ^ (m + 1) := by rw [pow_succ]; omega
  obtain ⟨i, hi, -, t, ht, ht', hs⟩ := point_exists (Nat.succ_pos m) (by omega) htotal
  obtain ⟨i, rfl⟩ : ∃ l, i = l + 1 := ⟨i - 1, by omega⟩
  rw [Nat.cast_add] at hs
  rw [hs, curve_join_point m r i ht ht']
  rw [point_succ] at hs
  rcases le_or_gt (point m (i + 1) t) (a : ℝ) with h | h
  · exact add_le_add (curve_mono _ _ h) ((curve_mono _ _ h).trans (le_max_right _ _))
  refine le_trans ?_ (add_le_add le_rfl (le_max_left _ _))
  have hba' : (b : ℝ) ≤ a := by exact_mod_cast hba
  cases i with
  | zero =>
    rw [point_zero] at hs
    have hb : (0 : ℝ) < b := by linarith only [h, hs, ht]
    have hb' : 1 ≤ b := Nat.cast_pos.mp hb
    exact first_segment m r ht ht' (by exact_mod_cast hb') hba' h.le hs
  | succ i =>
    have he : curve m r (point m (i + 1 + 1) t) =
        curve m (r + 1) (point m (i + 1) t) := by
      rw [curve_point _ _ _ (by omega : 1 ≤ i + 1 + 1) ht ht',
        curve_point _ _ _ (Nat.succ_pos i) ht ht', show i + 1 + 1 + r = i + 1 + (r + 1) by omega]
    rw [he]
    exact curve_pair m (r + 1) h.le hba' hs

end FourRoute.Harper
end
