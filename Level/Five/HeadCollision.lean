module

public import Level.Five.HeadCollisionPack
public import Level.Five.HeadStop

/-!
# Collision energy of retained binary heads

Sum the per-count packing estimates over any set of counts. The first
term is bounded by the total fair mass. The second is paid by the offset
moment of the heads that survived the multiplier test.
-/

@[expose] public section

namespace CollatzLocal.Five

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime

variable {n H : ℕ} {V : Finset BWord}

/-- The energy is relative to uniform probability at the full precision `n`. -/
theorem head_collision (hsize : 3 ^ n ≤ 2 ^ H) (hV : V ⊆ allWords H) (D : Finset ℕ) :
    ∑ d ∈ D, residueAvg n (fun y => headDensity n H V d y ^ 2) ≤
      1 + 2 * ((∑ w ∈ V, (boff w : ℝ)) / 2 ^ H) := by
  have hcard : (V.card : ℝ) ≤ 2 ^ H := by
    exact_mod_cast (card_le_card hV).trans_eq (card_allWords H)
  refine (sum_le_sum fun d _ => headDensity_square hsize hV d).trans ?_
  rw [← sum_div, sum_fiberwise_eq_sum_filter]
  have hsum : (∑ w ∈ V with ones w ∈ D, (1 + 2 * (boff w : ℝ))) ≤
      ∑ w ∈ V, (1 + 2 * (boff w : ℝ)) := by
    refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun w _ _ => ?_
    have hb : (0 : ℝ) ≤ boff w := by exact_mod_cast boff_nonneg w
    positivity
  refine (div_le_div_of_nonneg_right hsum (by positivity : (0 : ℝ) ≤ 2 ^ H)).trans ?_
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, ← mul_sum, add_div, mul_div_assoc]
  exact add_le_add ((div_le_one (by positivity)).mpr hcard) le_rfl

private theorem safe_subset {B : ℝ} (hV : V ⊆ safeHeads B H) : V ⊆ allWords H :=
  fun _ hw => mem_allWords.mpr (mem_safeHeads.mp (hV hw)).1

/-- Any real barrier, allowing additional count and path restrictions. -/
theorem head_collision_log {B : ℝ} (hsize : 3 ^ n ≤ 2 ^ H) (hB : 1 ≤ B)
    (hV : V ⊆ safeHeads B H) (D : Finset ℕ) :
    ∑ d ∈ D, residueAvg n (fun y => headDensity n H V d y ^ 2) ≤
      1 + Real.log (3 / 2 * B) / (2 * (3 / 4 * Real.log 3 - Real.log 2)) :=
  (head_collision hsize (safe_subset hV) D).trans (head_offset_scaled_le hB hV)

/-- Early bands use the dyadic multiplier barrier. -/
theorem head_collision_dyadic {c : ℕ} (hsize : 3 ^ n ≤ 2 ^ H)
    (hV : V ⊆ safeHeads ((2 : ℝ) ^ c) H) (D : Finset ℕ) :
    ∑ d ∈ D, residueAvg n (fun y => headDensity n H V d y ^ 2) ≤
      (6716 + 7000 * (c : ℝ)) / 2616 :=
  (head_collision hsize (safe_subset hV) D).trans (head_offset_dyadic_le hV)

/-- The square barrier for the later bands. -/
theorem head_collision_square {N : ℝ} (hsize : 3 ^ n ≤ 2 ^ H) (hN : 8 ≤ N)
    (hV : V ⊆ safeHeads (N ^ 2) H) (D : Finset ℕ) :
    ∑ d ∈ D, residueAvg n (fun y => headDensity n H V d y ^ 2) ≤ 9 * Real.log N :=
  (head_collision hsize (safe_subset hV) D).trans (head_offset_square_le hN hV)

end CollatzLocal.Five
end
