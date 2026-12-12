module

public import Level.Five.LateMomentExcess
public import Level.Five.LateMomentTransfer

/-!
# A single moment step tested at the same generation

The one-block negative marker starts at the next parent generation.
Both markers and the old excess are evaluated with the same final
weight, making the pointwise two-block inequality applicable.
-/

@[expose] public section
namespace CollatzLocal.Five.LateMoment

open Finset CollatzPosDens.Level.FixedTime LateSchedule LatePrices

variable {t j : ℕ}

private noncomputable def triple (t j : ℕ) (f : BWord → BWord → BWord → ℝ) : ℝ :=
  ∑ u ∈ parents j, ∑ v ∈ block j, ∑ z ∈ block (j + 1),
    rawTerm t ((u ++ v) ++ z) * f u v z

private theorem parents_next (j : ℕ) (f : BWord → ℝ) :
    ∑ w ∈ parents (j + 1), f w = ∑ u ∈ parents j, ∑ v ∈ block j, f (u ++ v) :=
  family_sum row5 (95 + j) f

private theorem triple_next (t j : ℕ) :
    triple t j (fun u v _ => excess (j + 1) (u ++ v)) = moment t (j + 1) := by
  rw [moment, parents_next]
  simp only [triple, one, sum_mul]

private theorem triple_old (t j : ℕ) :
    triple t j (fun u _ _ => excess j u) = ∑ u ∈ parents j, two t j u * excess j u := by
  simp only [triple, two, one, sum_mul]

private theorem triple_plus (t j : ℕ) :
    triple t j (fun _ v z => positive (lateLength j) (jointLength j) (ones (v ++ z))) =
      marked t j (both j) (positive (lateLength j) (jointLength j)) := by
  unfold triple marked
  refine sum_congr rfl fun u _ => ?_
  rw [both, sum_concat (block_subset _ _)]
  simp only [block, List.append_assoc]

private theorem triple_minus (t j : ℕ) :
    triple t j (fun _ _ z => negative (lateLength (j + 1)) (B (j + 1)) (ones z)) =
      marked t (j + 1) (block (j + 1)) (negative (lateLength (j + 1)) (B (j + 1))) := by
  rw [marked, parents_next]
  rfl

theorem sum_step (t : ℕ) (hj : Middle j) (hn : Middle (j + 1)) :
    moment t (j + 1) ≤ (∑ u ∈ parents j, two t j u * excess j u) +
      root j * marked t j (both j) (positive (lateLength j) (jointLength j)) +
      root (j + 1) *
        marked t (j + 1) (block (j + 1)) (negative (lateLength (j + 1)) (B (j + 1))) := by
  rw [← triple_next, ← triple_old, ← triple_plus, ← triple_minus]
  simp only [triple, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun u _ => sum_le_sum fun v hv => sum_le_sum fun z hz => ?_
  have h := mul_le_mul_of_nonneg_left (excess_step hj hn u hv hz)
    (rawTerm_nonneg t ((u ++ v) ++ z))
  linarith only [h]

theorem moment_step (hm : Comparison (masses t)) (hs : SubfamilyComparison t)
    (hc : BlockBounds t) (hj : Middle j) (hn : Middle (j + 1)) :
    moment t (j + 1) ≤ moment t j + 0.295 * masses t 1 * root j := by
  have hp := root_pos j
  have hb := b_pos hm.base
  have h₁ := hs.transfer (c := 54 * root j) (by positivity) (fun _ hu => excess_bound hj hu)
  have h₂ := mul_le_mul_of_nonneg_left (hc.plus j hj) hp.le
  have h₃ := mul_le_mul_of_nonneg_left (hc.minus (j + 1) hn) (root_pos (j + 1)).le
  have h₄ := mul_le_mul_of_nonneg_left (E_le j hm.base (hm.mass_le j)) hp.le
  have h₅ := mul_le_mul_of_nonneg_left (root_upper j) hb.le
  linarith only [sum_step t hj hn, h₁, h₂, h₃, h₄, h₅, mul_pos hb hp]

theorem moment_zero (t : ℕ) (hj : (lateLength j : ℝ) ≤ 1.120001 * 2 ^ 40) :
    moment t j = 0 := by
  refine sum_eq_zero fun u hu => ?_
  rw [excess_zero hj hu, mul_zero]

theorem moment_bound (hm : Comparison (masses t)) (hs : SubfamilyComparison t)
    (hc : BlockBounds t) (hj : (lateLength j : ℝ) < 2 ^ 65) :
    moment t j ≤ 5.1 * masses t 1 * root j := by
  have hb := b_pos hm.base
  induction j with
  | zero =>
    have h : (lateLength 0 : ℝ) ≤ 1.120001 * 2 ^ 40 :=
      Entry.reset_real.2.1.trans (by norm_num)
    rw [moment_zero t h]
    exact mul_nonneg (by positivity) (root_pos _).le
  | succ j ih =>
    rcases lt_or_ge (lateLength j : ℝ) (2 ^ 40) with hl | hl
    · have h := (late_bounds j).2.2.trans
        (mul_le_mul_of_nonneg_left hl.le (by norm_num : (0 : ℝ) ≤ 1.120001))
      rw [moment_zero t h]
      exact mul_nonneg (by positivity) (root_pos _).le
    have hlt : (lateLength j : ℝ) < lateLength (j + 1) := Nat.cast_lt.mpr (late_bounds j).2.1
    have hmid : Middle j := ⟨hl, hlt.trans hj⟩
    have hn : Middle (j + 1) := ⟨hl.trans hlt.le, hj⟩
    linarith only [moment_step hm hs hc hmid hn, ih hmid.2,
      mul_le_mul_of_nonneg_left (root_lower j) hb.le, mul_pos hb (root_pos j)]

end CollatzLocal.Five.LateMoment
end
