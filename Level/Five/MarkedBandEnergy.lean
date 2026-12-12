module

public import Level.Five.MarkedBandFourier
public import Level.Five.MarkedStreamMoment
public import Level.Five.HeadBoundSum
public import Level.Five.ParentPair

/-!
# Mean-square and exceptional costs for a marked horizon

The marker multiplies the norm of the continuation only once. On the
discarded heads a direct absolute bound charges their fair mass.
-/

@[expose] public section
namespace CollatzLocal.Five.MarkedBand

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime

variable {H L B D m n a : ℕ} {V : Finset BWord} {J : Finset ℕ}
  {ξ : ResidueGroup a} {F : ℕ → ℝ} {C : ℝ}

theorem suffix_energy (hma : m < a) (hξ : IsUnit ξ)
    (hdepth : ∀ d ∈ J, d + 1158 ≤ m + 1) (hC : 0 < C) (hF : ∀ d, |F d| ≤ C) :
    (∑ d ∈ J, ‖suffix a d H L ξ F‖ ^ 2) ≤
      C ^ 2 * ((0.00001 : ℝ) ^ 2 * ∑ d ∈ J, (1000 / ((m + 1 - d : ℕ) : ℝ)) ^ 5) := by
  rw [mul_sum, mul_sum]
  refine sum_le_sum fun d hd => ?_
  have := hdepth d hd
  refine (Marked.shiftedStream_allCount_sq (d := d) (by omega) H L hξ hC hF).trans ?_
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply pow_le_pow_left₀ (by positivity)
  exact div_le_div_of_nonneg_left (by norm_num) (Nat.cast_pos.mpr (by omega))
    (Nat.cast_le.mpr (by omega))

theorem energy (hmn : m < n) (hn : n ≤ D) (hV : V ⊆ allWords H)
    (hJ : ∀ w ∈ V, ones w ∈ J) (hdepth : ∀ d ∈ J, d + 1158 ≤ m + 1)
    (hHB : H ≤ B) (hBD : B ≤ D) (hC : 0 < C) (hF : ∀ d, |F d| ≤ C) :
    residueAvg D (fun y => detail m n (weighted D (extend V (B - H)) F) y ^ 2) ≤
      C ^ 2 * (((0.00001 : ℝ) ^ 2 * ∑ d ∈ J, (1000 / ((m + 1 - d : ℕ) : ℝ)) ^ 5) *
        ∑ d ∈ J, residueAvg n (fun y => headDensity n H V d y ^ 2)) := by
  rw [← mul_assoc]
  refine head_sum_energy hmn.le hn _ H V J
    (mul_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => by positivity))) ?_
  intro a hma han ξ hξ
  have hD : H + (B - H) ≤ D := by omega
  exact ⟨fun d => suffix a d H (B - H) ξ F, extend_fxDft hV hJ hD (han.trans hn) hξ F,
    suffix_energy hma hξ hdepth hC hF⟩

theorem omitted (hV : V ⊆ allWords H) (hHB : H ≤ B) (hBD : B ≤ D)
    (hF : ∀ d, |F d| ≤ C) :
    residueAvg D (fun y => |markedBits D B F y - weighted D (extend V (B - H)) F y|) ≤
      C * bmass (allWords H \ V) := by
  have hu : extend V (B - H) ⊆ allWords B := by
    simpa only [Nat.add_sub_of_le hHB] using extend_subset hV (B - H)
  have hs : allWords B \ extend V (B - H) = extend (allWords H \ V) (B - H) := by
    rw [extend_complement hV, Nat.add_sub_of_le hHB]
  calc
    _ ≤ residueAvg D (fun y => C * groupMass D (allWords B \ extend V (B - H)) y) := by
      refine residueAvg_mono fun y => ?_
      rw [all_eq, weighted, weighted, ← sum_sdiff_eq_sub hu, groupMass, mul_sum]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun w _ => ?_)
      have hp : 0 ≤ bT D 0 w (fun _ => 1) y := bT_nonneg (fun _ => zero_le_one) y
      rw [abs_mul, abs_of_nonneg hp]
      exact mul_le_mul_of_nonneg_right (hF _) hp
    _ = C * residueAvg D (groupMass D (allWords B \ extend V (B - H))) := by
      rw [residueAvg_def, residueAvg_def, ← mul_sum, mul_left_comm]
    _ = _ := by
      rw [groupMass_mean (fixed_words_counts sdiff_subset hBD), hs, bmass_extend]

end CollatzLocal.Five.MarkedBand
end
