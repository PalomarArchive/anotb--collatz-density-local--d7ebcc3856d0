module

public import Level.Five.FirstSelect
public import Level.Five.ClockLateVisit

/-!
# Numerical and analytic inputs at precision 99,652

The terminal estimate is needed only at generations that can
contribute a start at the specified scale.
-/

@[expose] public section
namespace CollatzLocal.Five

open Finset CollatzPosDens.Level.FixedTime

def lateLength (j : ℕ) := Entry.S (95 + j)

theorem late_next (j : ℕ) :
    lateLength (j + 1) = lateLength j + (120 * lateLength j + 999) / 1000 := by
  have hm (i : ℕ) : Entry.S i ≤ Entry.S (i + 1) := by
    rw [Entry.S_next]
    omega
  have h : Entry.threshold ≤ Entry.S (95 + j) :=
    le_trans Entry.reset.1 ((monotone_nat_of_le_succ hm) (by omega))
  unfold lateLength
  rw [← Nat.add_assoc, Entry.S_next, Entry.B, Entry.lengthOf, ite_eq_right (not_lt.mpr h)]

theorem late_bounds (j : ℕ) :
    2 ^ 31 ≤ lateLength j ∧ lateLength j < lateLength (j + 1) ∧
    (lateLength (j + 1) : ℝ) ≤ 1.120001 * lateLength j := by
  have hm (i : ℕ) : lateLength i ≤ lateLength (i + 1) := by
    rw [late_next]; omega
  have h : 2 ^ 31 ≤ lateLength j :=
    le_trans Entry.reset.1 ((monotone_nat_of_le_succ hm) (Nat.zero_le j))
  have hr : 1000000 * lateLength (j+1) ≤ 1120001 * lateLength j := by
    rw [late_next]; omega
  have hr' : 1000000 * (lateLength (j+1) : ℝ) ≤ 1120001 * lateLength j := by exact_mod_cast hr
  exact ⟨h, by rw [late_next]; omega, by linarith only [hr']⟩

def EarlyEstimate : Prop :=
  ∀ t : ℕ, FourRoute.Trace 1 t 5791673 3752023969 → Odd t →
    0.62 + 0.18 * massAt t 0 ≤ massAt t 1 → EntryComparison (massAt t)

def TerminalEstimate (P : ℕ → ℕ → ℕ → BWord → BWord → Prop) : Prop :=
  ∀ t : ℕ, FourRoute.Trace 1 t 5791673 3752023969 → Odd t →
    0.14 ≤ massAt t 96 → massAt t 95 ≤ 2 * massAt t 96 →
    ∀ N : ℕ, (2 : ℝ) ^ (2 ^ 32 : ℕ) ≤ N → ∀ j : ℕ,
      0.2243 * lateLength j ≤ clockLevel N t → clockLevel N t ≤ 0.2517 * lateLength j →
      ∃ V : Finset (BWord × BWord), (1 / 5000 ≤ ∑ p ∈ V, (bwt p.1 : ℝ) * bwt p.2) ∧
        ∀ p ∈ V, P N t (lateLength j) p.1 p.2

theorem count_of_two_estimates (early : EarlyEstimate) (late : TerminalEstimate LateVisit)
    (N : ℕ) : ⌊(1 / 2 ^ 2 ^ 32 : ℚ) * N⌋₊ ≤ (clockBand N).card := by
  obtain ⟨t, h, hs, _, m, hratio⟩ := selected_entry early
  exact clock_count_of_late_family (S := lateLength) hs.odd h
    Entry.reset_real.1 Entry.reset_real.2.1 (fun i => (late_bounds i).2.1)
    (fun i => (late_bounds i).2.2) (late t h hs.odd m hratio N)

end CollatzLocal.Five
end
