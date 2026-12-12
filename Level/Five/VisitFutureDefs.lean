module

public import Level.Five.ClockLate
public import Level.FixedTime.Transfer

/-!
# Probabilities of prescribed visit lengths

A positive number of further letters is realized by a binary word
ending in one. With no further letters the total is exactly zero.
-/

@[expose] public section
namespace CollatzLocal.Five
open Finset CollatzPosDens.Level.FixedTime

noncomputable def hitProb (i L : ℕ) : ℝ :=
  if i = 0 then (if L = 0 then 1 else 0)
  else bmass ((allWords L).filter (fun w => ones w = i ∧ w.getLast? = some true))

noncomputable def reachProb (ℓ : ℝ) (a T d : ℕ) : ℝ :=
  if a ≤ d ∧ T ≤ lateB ℓ d then hitProb (d - a) (lateB ℓ d - T) else 0

@[simp] theorem hitProb_zero (L : ℕ) :
    hitProb 0 L = if L = 0 then 1 else 0 := by simp [hitProb]

theorem hitProb_of_pos {i : ℕ} (hi : 0 < i) (L : ℕ) :
    hitProb i L =
      bmass ((allWords L).filter (fun w => ones w = i ∧ w.getLast? = some true)) := by
  rw [hitProb, ite_eq_right hi.ne']

theorem hitProb_nonneg (i L : ℕ) : 0 ≤ hitProb i L := by
  unfold hitProb
  split
  · split <;> norm_num
  · exact sum_nonneg fun _ _ => by positivity

theorem reachProb_nonneg (ℓ : ℝ) (a T d : ℕ) : 0 ≤ reachProb ℓ a T d := by
  unfold reachProb
  split
  · exact hitProb_nonneg _ _
  · exact le_rfl

end CollatzLocal.Five
end
