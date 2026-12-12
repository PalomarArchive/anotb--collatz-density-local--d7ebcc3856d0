module

public import Level.Five.LatePrices
public import Level.Five.ParentPair

/-!
# Complete-block markers and the retained parent family

The two marker estimates use the full appended count. The parent
marker uses the excess above a fixed allowance for the first length
past 2^40. This avoids recording a separate ancestor in each word.
-/

@[expose] public section
namespace CollatzLocal.Five.LateMoment

open Finset CollatzPosDens.Level.FixedTime LateSchedule LatePrices

noncomputable abbrev parents (j : ℕ) := row5.fam (95 + j)
noncomputable abbrev block (j : ℕ) := row5.blk (95 + j + 1)
noncomputable abbrev both (j : ℕ) := concat (block j) (block (j + 1))
noncomputable abbrev jointLength (j : ℕ) := B j + B (j + 1)

def Middle (j : ℕ) : Prop :=
  (2 : ℝ) ^ 40 ≤ lateLength j ∧ (lateLength j : ℝ) < 2 ^ 65

noncomputable def positive (S V d : ℕ) : ℝ :=
  min 7 (max ((d : ℝ) - (V : ℝ) / 2) 0 / Real.sqrt S)

noncomputable def negative (S V d : ℕ) : ℝ :=
  min 7 (max ((V : ℝ) / 2 - (d : ℝ)) 0 / Real.sqrt S)

noncomputable def marked (t j : ℕ) (V : Finset BWord) (F : ℕ → ℝ) : ℝ :=
  ∑ u ∈ parents j, ∑ v ∈ V, rawTerm t (u ++ v) * F (ones v)

/-- The two complete-block estimates (C), only in the middle range. -/
structure BlockBounds (t : ℕ) : Prop where
  plus : ∀ j, Middle j →
    marked t j (both j) (positive (lateLength j) (jointLength j)) ≤ 0.162 * masses t 1
  minus : ∀ j, Middle j →
    marked t j (block j) (negative (lateLength j) (B j)) ≤ 0.122 * masses t 1

/-- The subfamily form of (7), on a common residue group. -/
def SubfamilyComparison (t : ℕ) : Prop :=
  ∀ (j : ℕ) (W : Finset BWord), W ⊆ parents j →
    |weigh t W (groupMass (jointLength j) (both j)) -
      weigh t W (groupMass (jointLength j) (block j))| ≤ E j (masses t j)

noncomputable def one (t j : ℕ) (u : BWord) : ℝ :=
  ∑ v ∈ block j, rawTerm t (u ++ v)

noncomputable def two (t j : ℕ) (u : BWord) : ℝ :=
  ∑ v ∈ block j, one t (j + 1) (u ++ v)

noncomputable def allowance : ℝ := 54 * Real.sqrt (1.120001 * 2 ^ 40)

noncomputable def excess (j : ℕ) (u : BWord) : ℝ :=
  max ((ones u : ℝ) - (lateLength j : ℝ) / 2 - allowance) 0

noncomputable def moment (t j : ℕ) : ℝ :=
  ∑ u ∈ parents j, one t j u * excess j u

open scoped Classical in
noncomputable def retained (j : ℕ) : Finset BWord :=
  (parents j).filter fun u => LateCounts (lateLength j) (ones u)

noncomputable def retainedMass (t j : ℕ) : ℝ := ∑ u ∈ retained j, one t j u

open scoped Classical in
theorem retained_mem {j : ℕ} {u : BWord} :
    u ∈ retained j ↔ u ∈ parents j ∧ LateCounts (lateLength j) (ones u) :=
  mem_filter

theorem retained_subset (j : ℕ) : retained j ⊆ parents j :=
  fun _ hw => (retained_mem.mp hw).1

end CollatzLocal.Five.LateMoment
end
