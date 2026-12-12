module

public import Level.Five.LateCompare
public import Level.Five.MarkerPair
public import Level.Five.MeanHalf
public import Level.Five.MarkerCosts
public import Level.Five.MarkedLow
public import Level.Five.MarkedBand

/-!
# The two clipped count moments

The prefix has deterministic length. At its end, except on a set
of small binary measure, all digits of the low projection have
already been fixed. The remaining bits give a centered binomial count.
-/

@[expose] public section
namespace CollatzLocal.Five.LateMoment

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime
open LatePair LateSchedule LatePrices

variable {t j q L : ℕ} {V : Finset BWord} {F : ℕ → ℝ}

theorem marked_reference (ht : 1 ≤ t) (hj : Middle j) :
    weigh t (parents j) (proj (kM j) (bits (lateLength j) (lateLength j))) ≤
      masses t (j+1) + D j (masses t j) (kM j) := by
  have h := (abs_le.mp (reference ht (Subset.refl (parents j)) (marked_floor hj)
    (min_M j) (B_le j))).2
  have hhi := (high_le_block j).trans (B_le j)
  have hw : weigh t (parents j) (groupMass (lateLength j) (block j)) = masses t (j+1) := by
    rw [block, parents, weigh_one t (95 + j) hhi, masses, Nat.add_assoc]
  rw [hw] at h
  exact (sub_le_iff_le_add'.mp h)

noncomputable def prefixPrice (j L : ℕ) : ℝ :=
  1 / 32 + Real.sqrt L / (4 * Real.sqrt (lateLength j))

theorem marked_ledger (ht : 1 ≤ t) (hj : Middle j) (hV : V ⊆ allWords L)
    (hcnt : ∀ w ∈ V, ones w ≤ q)
    (hfit : 1585 * q ≤ 1000 * L) (hl : L ≤ lateLength j)
    (hk : kM j ≤ q) (hq : (q : ℝ) ≤ 0.1275 * lateLength j)
    (hhead : lowHead j ≤ L) (hF : ∀ d, 0 ≤ F d ∧ F d ≤ 7)
    (hm : ∀ d : ℕ, |(d : ℝ) - (lowHead j : ℝ) / 2| ≤ Real.sqrt (lateLength j) / 32 →
      (∑ v ∈ allWords (L - lowHead j), F (d + ones v)) ≤
        (2 : ℝ) ^ (L - lowHead j) * prefixPrice j L) :
    marked t j V F ≤
      prefixPrice j L * (masses t (j+1) + D j (masses t j) (kM j)) +
      K j * (7 / 2 ^ 80) +
      (√(K j * masses t j) * (7 * g j (kM j)) + K j * (7 * h (kM j))) := by
  have hqN : q ≤ lateLength j := by omega
  have hprice : 0 ≤ prefixPrice j L := by unfold prefixPrice; positivity
  have hw := Subset.refl (parents j)
  obtain ⟨R, hR, hR', he⟩ := hj.marked_low hhead hl hF hprice hm
  have he' := weigh_projection_upper hR he (hk.trans hqN) ht hw ((Nat.cast_le.mpr hk).trans hq)
  have hlow := he'.trans (add_le_add (mul_le_mul_of_nonneg_left (marked_reference ht hj) hprice)
    (mul_le_mul_of_nonneg_left hR' (K_pos j).le))
  have hprec : 10000 * q ≤ 1275 * lateLength j := by
    have : 10000 * (q : ℝ) ≤ 1275 * lateLength j := by linarith only [hq]
    exact_mod_cast this
  have hband := markedBits_bandBound (marked_floor hj) hk hprec hqN hl hfit hF
  have hhi := bound_test ht hw hq hk hqN hband
    (mul_nonneg (by norm_num) (g_nonneg _ _))
  unfold detail at hhi
  rw [weigh_sub] at hhi
  refine (marked_le_proj t j hV hcnt hqN (fun d => (hF d).1)).trans ?_
  exact (sub_le_iff_le_add'.mp (abs_le.mp hhi).2).trans (add_le_add hlow le_rfl)

theorem both_markers (ht : 1 ≤ t) (hM : Comparison (masses t)) : BlockBounds t := by
  constructor
  · intro j hj
    refine (marked_ledger ht hj (both_subset j) (both_count j) (joint_size j) (joint_le j)
      ((min_M j).trans (min_two j)) (joint_high j) hj.lowHead_joint
      (F := positive (lateLength j) (jointLength j)) ?_ ?_).trans (marker_cost_two hM hj)
    · intro d
      exact ⟨by unfold positive; positivity, min_le_left _ _⟩
    · intro d hd
      exact mean_positive_shift hj.lowHead_joint hd (by have := (late_bounds j).1; omega)
  · intro j hj
    refine (marked_ledger ht hj (first_subset j) (first_count j) (first_size j) (B_le j)
      ((min_M j).trans (min_first j)) (hi_max j) hj.lowHead_block
      (F := negative (lateLength j) (B j)) ?_ ?_).trans (marker_cost_one hM hj)
    · intro d
      exact ⟨by unfold negative; positivity, min_le_left _ _⟩
    · intro d hd
      exact mean_negative_shift hj.lowHead_block hd (by have := (late_bounds j).1; omega)

end CollatzLocal.Five.LateMoment
end
