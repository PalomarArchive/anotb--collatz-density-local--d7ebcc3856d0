module

public import Level.Five.VisitFutureDefs
import Level.Five.KrawPhaseWord

/-!
# Terminal visits after the first bit

When a positive count is required the next bit either leaves the
count unchanged or consumes one letter. The last letter must coincide
with the end of the word, including the empty word for zero letters.
-/

@[expose] public section
namespace CollatzLocal.Five
open Finset CollatzPosDens.Level.FixedTime

private noncomputable def hitWeight (i : ℕ) (w : BWord) : ℝ :=
  if ones w = i ∧ (w = [] ∨ w.getLast? = some true) then ((2 : ℝ) ^ w.length)⁻¹ else 0

private theorem hitProb_sum (i L : ℕ) :
    hitProb i L = ∑ w ∈ allWords L, hitWeight i w := by
  cases i with
  | zero =>
    cases L with
    | zero => simp [allWords, hitWeight]
    | succ L =>
      rw [hitProb_zero, ite_eq_right (Nat.succ_ne_zero _), eq_comm]
      refine sum_eq_zero fun w hw => ?_
      rw [hitWeight, ite_eq_right]
      rintro ⟨h, rfl | he⟩
      · have hl := mem_allWords.mp hw
        simp at hl
      · obtain ⟨u, rfl⟩ := List.getLast?_eq_some_iff.mp he
        rw [ones_append, show ones [true] = 1 by rfl] at h
        omega
  | succ i =>
    rw [hitProb_of_pos (by omega), bmass, sum_filter]
    refine sum_congr rfl fun w _ => ?_
    by_cases he : w = []
    · simp [he, hitWeight]
    · simp [hitWeight, he]

private theorem hitWeight_false (i : ℕ) (w : BWord) :
    2 * hitWeight (i + 1) (false :: w) = hitWeight (i + 1) w := by
  cases w with
  | nil => simp [hitWeight]
  | cons b w =>
    simp [hitWeight, ones, pow_succ', mul_ite]
    split <;> ring

private theorem hitWeight_true (i : ℕ) (w : BWord) :
    2 * hitWeight (i + 1) (true :: w) = hitWeight i w := by
  cases w with
  | nil => simp [hitWeight, ones, mul_ite, eq_comm]
  | cons b w =>
    simp [hitWeight, ones, pow_succ', mul_ite]
    split <;> ring

theorem hitProb_step (i L : ℕ) :
    2 * hitProb (i + 1) (L + 1) = hitProb (i + 1) L + hitProb i L := by
  rw [hitProb_sum, Kraw.sum_words_cons, mul_add, mul_sum, mul_sum, hitProb_sum, hitProb_sum]
  simp_rw [hitWeight_false, hitWeight_true]

theorem hitProb_empty {i : ℕ} (hi : 0 < i) : hitProb i 0 = 0 := by
  rw [hitProb_of_pos hi, bmass, sum_filter]
  simp [allWords]

theorem reachProb_self (ℓ : ℝ) (a T : ℕ) :
    reachProb ℓ a T a = if T = lateB ℓ a then 1 else 0 := by
  rw [reachProb, Nat.sub_self, hitProb_zero]
  split_ifs <;> first | rfl | omega

theorem reachProb_late {ℓ : ℝ} {a T d : ℕ} (ha : a < d) (hT : lateB ℓ d ≤ T) :
    reachProb ℓ a T d = 0 := by
  rw [reachProb, Nat.sub_eq_zero_of_le hT, hitProb_empty (by omega)]
  simp

theorem reachProb_step (ℓ : ℝ) {a d : ℕ} (ha : a < d) (T : ℕ) :
    2 * reachProb ℓ a T d =
      reachProb ℓ a (T + 1) d + reachProb ℓ (a + 1) (T + 1) d := by
  rcases lt_or_ge T (lateB ℓ d) with h | h
  · have ht : T + 1 ≤ lateB ℓ d := h
    rw [reachProb, ite_eq_left ⟨ha.le, h.le⟩, reachProb, ite_eq_left ⟨ha.le, ht⟩,
      reachProb, ite_eq_left ⟨ha, ht⟩]
    have hi : d - (a + 1) + 1 = d - a := by omega
    have hL : lateB ℓ d - (T + 1) + 1 = lateB ℓ d - T := by omega
    simpa only [hi, hL] using hitProb_step (d - (a + 1)) (lateB ℓ d - (T + 1))
  · have ht : ¬ T + 1 ≤ lateB ℓ d := by omega
    rw [reachProb_late ha h]
    simp [reachProb, ht]

end CollatzLocal.Five
end
