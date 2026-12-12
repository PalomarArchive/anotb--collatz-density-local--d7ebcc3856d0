module

public import Level.Six.Tail
public import Level.Dyadic.Group

/-!
# The discarded mass of the joint cut

Grouping the second word by its count and then concatenating the two
words gives exactly the one-sided tail for a block of length k + m.
-/

@[expose] public section

namespace CollatzLocal.Binary
open Finset CollatzPosDens.Level.FixedTime

private theorem pair_words (k m : ℕ) :
    allWords (k + m) =
      (allWords k ×ˢ allWords m).image (fun p => p.1 ++ p.2) := by
  ext w
  simp only [mem_allWords, mem_image, mem_product]
  constructor
  · intro hw
    refine ⟨(w.take k, w.drop k), ⟨?_, ?_⟩, List.take_append_drop _ _⟩
    · rw [List.length_take, hw, min_eq_left (Nat.le_add_right _ _)]
    · rw [List.length_drop, hw, Nat.add_sub_cancel_left]
  · rintro ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    exact (List.length_append).trans (congrArg₂ Nat.add hu hv)

private theorem pair_count (s m : ℕ) (w : BWord) :
    (∑ v ∈ allWords m, if 5 * s < 6 * ones (w ++ v) then (1 : ℝ) else 0) =
      ∑ j ∈ range (m + 1), if 5 * s < 6 * (ones w + j) then ((part m j).card : ℝ) else 0 := by
  rw [← sum_fiberwise_of_maps_to (s := allWords m) (g := ones) (t := range (m + 1))
    (fun v hv => mem_range.mpr
      (Nat.lt_succ_of_le ((ones_le_length v).trans_eq (mem_allWords.mp hv))))]
  refine sum_congr rfl fun j _ => ?_
  trans ∑ _v ∈ part m j, if 5 * s < 6 * (ones w + j) then (1 : ℝ) else 0
  · refine sum_congr rfl fun v hv => ?_
    rw [ones_append, (mem_filter.mp hv).2]
  · by_cases h : 5 * s < 6 * (ones w + j) <;> simp [h]

theorem pair_tail {s k m : ℕ} (hs : 2048 < s) (hn : 1 ≤ k + m) (hns : 63 * (k + m) ≤ 100 * s) :
    (∑ w ∈ allWords k, ∑ j ∈ range (m + 1),
      if 5 * s < 6 * (ones w + j) then ((part m j).card : ℝ) else 0) * ((s : ℝ) / 2048) ^ 3 ≤
        0.02 * ((2 : ℝ) ^ k * 2 ^ m) := by
  have hinj : Set.InjOn (fun p : BWord × BWord => p.1 ++ p.2)
      (↑(allWords k ×ˢ allWords m) : Set (BWord × BWord)) := by
    rintro ⟨w, v⟩ hw ⟨w', v'⟩ hw' h
    have hl : w.length = w'.length :=
      (mem_allWords.mp (mem_product.mp hw).1).trans
        (mem_allWords.mp (mem_product.mp hw').1).symm
    obtain ⟨e₁, e₂⟩ := List.append_inj (show w ++ v = w' ++ v' from h) hl
    exact Prod.ext e₁ e₂
  have hcount : (#{u ∈ allWords (k + m) | 5 * s < 6 * ones u} : ℝ) =
      ∑ w ∈ allWords k, ∑ j ∈ range (m + 1),
        if 5 * s < 6 * (ones w + j) then ((part m j).card : ℝ) else 0 := by
    calc
      _ = ∑ u ∈ allWords (k + m), if 5 * s < 6 * ones u then (1 : ℝ) else 0 := by
        rw [← sum_filter]
        simp
      _ = _ := by
        rw [pair_words k m, sum_image hinj, sum_product]
        exact sum_congr rfl fun w _ => pair_count s m w
  rw [← hcount, ← pow_add]
  exact sign_tail hs hn hns

end CollatzLocal.Binary
end
