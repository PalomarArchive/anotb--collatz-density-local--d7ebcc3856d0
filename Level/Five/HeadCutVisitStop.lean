module

public import Level.Five.HeadCutVisitDefs
public import Level.Five.MarkedStreamMoment

/-!
# Splitting a visit at the conductor

The suffix after the last required one may be empty. In that case the
last bit of the stopped part is a one and the current visit is retained.
-/

@[expose] public section
namespace CollatzLocal.Five
open CollatzPosDens.Level.FixedTime Marked

variable {ℓ : ℝ} {r H d a i : ℕ} {v : BWord}

private theorem end_at_stop (hr : 0 < r) (hv : r ≤ ones v) (he : v.drop (stop r v) = []) :
    v.getLast? = some true := by
  induction v generalizing r with
  | nil => simp at hv; omega
  | cons b v ih =>
    cases r with
    | zero => omega
    | succ r =>
      cases b with
      | false =>
        have hv' : r + 1 ≤ ones v := by simpa [ones] using hv
        have he' : v.drop (stop (r + 1) v) = [] := by simpa [stop, Nat.one_add] using he
        have h := ih hr hv' he'
        cases v with
        | nil => simp at h
        | cons => rwa [List.getLast?_cons_cons]
      | true =>
        have hv' : r ≤ ones v := by simpa [ones] using hv
        have he' : v.drop (stop r v) = [] := by simpa [stop, Nat.one_add] using he
        rcases Nat.eq_zero_or_pos r with h | h
        · simp [h, stop] at he'
          simp [he']
        · have ht := ih h hv' he'
          cases v with
          | nil => simp at ht
          | cons => rwa [List.getLast?_cons_cons]

theorem visitAfter_stop_iff (hd : d < a) (hv : v ∈ allWords (lateB ℓ i - H))
    (ho : a - d ≤ ones v) :
    v ∈ visitAfter ℓ d H i ↔
      v.drop (stop (a - d) v) ∈ visitAfter ℓ a (H + stop (a - d) v) i := by
  have hr : 0 < a - d := by omega
  have hn : v ≠ [] := by rintro rfl; simp at ho; omega
  have hc : ones v = (a - d) + ones (v.drop (stop (a - d) v)) := by
    rcases count_at_stop ho v.length with ⟨_, he⟩ | ⟨hlt, _⟩
    · rw [List.take_length, ← List.length_drop, List.take_length] at he
      exact he
    · exact (not_lt.mpr (stop_le_length _ _) hlt).elim
  have ht : v.getLast? = some true ↔ v.drop (stop (a - d) v) = [] ∨
      (v.drop (stop (a - d) v)).getLast? = some true := by
    by_cases hz : v.drop (stop (a - d) v) = []
    · simp [hz, end_at_stop hr ho hz]
    · have he := List.getLast?_append_of_ne_nil (v.take (stop (a - d) v)) hz
      rw [List.take_append_drop] at he
      simp only [he, hz, false_or]
  rw [mem_visitAfter, mem_visitAfter, List.length_drop, mem_allWords.mp hv, Nat.sub_sub]
  have he : d + ones v = a + ones (v.drop (stop (a - d) v)) := by omega
  simp only [he, hn, false_or, ht]

end CollatzLocal.Five
end
