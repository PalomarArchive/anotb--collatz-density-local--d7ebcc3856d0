module

public import Level.Five.LateBands
public import Level.Five.LatePair
public import Level.Five.LateMoment

/-!
# The comparison after the reset

For a subfamily of parents the error only needs the total mass of
the whole family. Comparing the two next horizons controls the
change of this mass. Comparing with a longer binary horizon instead
feeds both the count restriction and the final visits.
-/

@[expose] public section
namespace CollatzLocal.Five.LatePair

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime
open LateSchedule LatePrices LateMoment

variable {t j k q N L : ℕ} {W V : Finset BWord}

theorem projection (ht : 1 ≤ t) (hw : W ⊆ parents j)
    (hV : V ⊆ allWords L) (hcnt : ∀ v ∈ V, ones v ≤ q)
    (hk : 2 ^ 20 ≤ k) (hkq : k ≤ q) (hq : (q : ℝ) ≤ 0.1275 * lateLength j)
    (hL : L ≤ N) (hn : q ≤ N) (hfit : 1585 * q ≤ 1000 * L) :
    |weigh t W (groupMass N V) - weigh t W (proj k (bits N L))| ≤
      √(K j * masses t j) * g j k + K j * (h k + (1 - bmass V)) := by
  have hs := LateBands.bits_bound hk hkq hq hL hn hfit
  have hb := bound_test ht hw hq hkq hn hs (g_nonneg _ _)
  unfold detail at hb
  rw [weigh_sub] at hb
  have he := weigh_trim hV hcnt hL le_rfl hn (spaced ht hw hq) (K_pos j).le
  refine (abs_sub_le _ (weigh t W (proj q (bits N L))) _).trans
    ((add_le_add he hb).trans ?_)
  exact le_of_eq (by ring)

theorem first (ht : 1 ≤ t) (hw : W ⊆ parents j)
    (hk : 2 ^ 20 ≤ k) (hle : k ≤ kA j) (hN : B j ≤ N) :
    |weigh t W (groupMass N (block j)) - weigh t W (proj k (bits N (B j)))| ≤
      √(K j * masses t j) * g j k + K j * (h k + p j) := by
  refine (projection ht hw (first_subset j) (first_count j) hk (hle.trans (min_first j))
    (hi_max j) hN ((high_le_block j).trans hN) (first_size j)).trans ?_
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (hoeffding j)) (K_pos j).le)

theorem low (ht : 1 ≤ t) (hw : W ⊆ parents j) (hle : k ≤ kA j) (hN : B j ≤ N) :
    |weigh t W (proj k (bits N N)) - weigh t W (proj k (bits N (B j)))| ≤
      K j * (2 * p j) := by
  refine (weigh_joint_low (first_subset j) (count_lower hle) hN le_rfl
    (hle.trans (min_first j)) ((high_le_block j).trans hN)
    (spaced ht hw (hi_max j)) (K_pos j).le).trans ?_
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (hoeffding j) (by norm_num)) (K_pos _).le

theorem reference (ht : 1 ≤ t) (hw : W ⊆ parents j)
    (hk : 2 ^ 20 ≤ k) (hle : k ≤ kA j) (hN : B j ≤ N) :
    |weigh t W (proj k (bits N N)) - weigh t W (groupMass N (block j))| ≤
      D j (masses t j) k := by
  refine (abs_sub_le _ (weigh t W (proj k (bits N (B j)))) _).trans ?_
  rw [abs_sub_comm (weigh t W (proj k (bits N (B j))))]
  exact (add_le_add (low ht hw hle hN) (first ht hw hk hle hN)).trans
    (le_of_eq (by unfold D; ring))

theorem both_loss (j : ℕ) : 1 - bmass (both j) ≤ 2 * p j := by
  have h₁ : 1 - bmass (block j) ≤ p j := hoeffding j
  have h₂ : 1 - bmass (block (j + 1)) ≤ p j := by
    unfold block
    rw [← Nat.add_assoc 95 j 1]
    exact hoeffding_next j
  have h₃ (i : ℕ) : 0 ≤ 1 - bmass (block i) := by
    rw [← mass_complement (first_subset i)]
    unfold bmass
    positivity
  rw [both, concat_mass (first_subset j)]
  linarith only [h₁, h₂, mul_nonneg (h₃ j) (h₃ (j + 1))]

theorem second (ht : 1 ≤ t) (hw : W ⊆ parents j) :
    |weigh t W (groupMass (jointLength j) (both j)) -
      weigh t W (proj (kA j) (bits (jointLength j) (jointLength j)))| ≤
      √(K j * masses t j) * g j (kA j) + K j * (h (kA j) + 2 * p j) := by
  refine (projection ht hw (both_subset j) (both_count j) (first_floor j) (min_two j)
    (joint_high j) le_rfl (Q_le j) (joint_size j)).trans ?_
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (both_loss j)) (K_pos _).le)

theorem subfamilies (ht : 1 ≤ t) : SubfamilyComparison t := by
  intro j W hw
  have hN : B j ≤ jointLength j := Nat.le_add_right _ _
  refine (abs_sub_le _ (weigh t W (proj (kA j) (bits (jointLength j) (jointLength j))))
    _).trans ?_
  refine (add_le_add (second ht hw) (reference ht hw (first_floor j) le_rfl hN)).trans ?_
  exact le_of_eq (by unfold D E; ring)

theorem stable (ht : 1 ≤ t) (hb : 0.14 ≤ massAt t 96) (ha : massAt t 95 ≤ 2 * massAt t 96) :
    Comparison (masses t) :=
  (subfamilies ht).comparison hb ha

end CollatzLocal.Five.LatePair
end
