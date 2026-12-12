module

public import Level.Five.HeadCutDefs
public import Level.Five.VisitDefs

/-!
# Heads and suffixes of a terminal visit

A visit at count i ends in a one. After a prescribed cut the remaining
word must end in a one unless it is empty. An empty word includes the
possibility of a visit at the current time.
-/

@[expose] public section
namespace CollatzLocal.Five
open Finset CollatzPosDens CollatzPosDens.Level.FixedTime

noncomputable def visitHead (ℓ : ℝ) (H : ℕ) (V : Finset BWord) (i : ℕ) : Finset BWord :=
  (visitAt ℓ i).filter (fun w => w.take H ∈ V)

noncomputable def visitMass (D : ℕ) (ℓ : ℝ) (H : ℕ) (V : Finset BWord) (m h : ℕ)
    (y : ResidueGroup D) : ℝ :=
  ∑ i ∈ Ioc m h, groupMass D (visitHead ℓ H V i) y

noncomputable def visitAfter (ℓ : ℝ) (a T i : ℕ) : Finset BWord :=
  (allWords (lateB ℓ i - T)).filter (fun v =>
    a + ones v = i ∧ (v = [] ∨ v.getLast? = some true))

variable {ℓ : ℝ} {H D m h a T i : ℕ} {w v : BWord} {V : Finset BWord}

theorem mem_visitHead :
    w ∈ visitHead ℓ H V i ↔ w ∈ visitAt ℓ i ∧ w.take H ∈ V := mem_filter

theorem mem_visitAfter :
    v ∈ visitAfter ℓ a T i ↔
      v.length = lateB ℓ i - T ∧ a + ones v = i ∧ (v = [] ∨ v.getLast? = some true) := by
  rw [visitAfter, mem_filter, mem_allWords]

theorem visitAfter_subset (ℓ : ℝ) (a T i : ℕ) :
    visitAfter ℓ a T i ⊆ allWords (lateB ℓ i - T) := filter_subset _ _

theorem visitHead_subset (hV : V ⊆ allWords H) (hH : H ≤ lateB ℓ i) :
    visitHead ℓ H V i ⊆ extend V (lateB ℓ i - H) := by
  intro u hu
  obtain ⟨hw, hv⟩ := mem_visitHead.mp hu
  rw [mem_extend_iff hV, Nat.add_sub_of_le hH]
  exact ⟨mem_allWords.mpr (mem_visitAt.mp hw).1, hv⟩

theorem visitAfter_of_append (hv : v ∈ allWords (lateB ℓ i - H))
    (hu : w ++ v ∈ visitHead ℓ H V i) : v ∈ visitAfter ℓ (ones w) H i := by
  obtain ⟨-, he, hl⟩ := mem_visitAt.mp (mem_visitHead.mp hu).1
  rw [ones_append] at he
  refine mem_visitAfter.mpr ⟨mem_allWords.mp hv, he, ?_⟩
  by_cases h : v = []
  · exact Or.inl h
  · exact Or.inr ((List.getLast?_append_of_ne_nil w h).symm.trans hl)

theorem visitHead_append_iff (hV : V ⊆ allWords H) (hH : H ≤ lateB ℓ i)
    (hw : w ∈ V) (hv : v ∈ allWords (lateB ℓ i - H)) (hi : ones w < i) :
    w ++ v ∈ visitHead ℓ H V i ↔ v ∈ visitAfter ℓ (ones w) H i := by
  refine ⟨visitAfter_of_append hv, fun h => ?_⟩
  obtain ⟨hl, he, ht⟩ := mem_visitAfter.mp h
  have hn : v ≠ [] := by rintro rfl; simp at he; omega
  have hw' := mem_allWords.mp (hV hw)
  rw [mem_visitHead, mem_visitAt, List.length_append, hw', hl, Nat.add_sub_of_le hH,
    ones_append, List.getLast?_append_of_ne_nil w hn, List.take_left' hw']
  exact ⟨⟨rfl, he, ht.resolve_left hn⟩, hw⟩

theorem visitMass_nonneg (D : ℕ) (ℓ : ℝ) (H : ℕ) (V : Finset BWord) (m h : ℕ)
    (y : ResidueGroup D) : 0 ≤ visitMass D ℓ H V m h y :=
  sum_nonneg fun _ _ => groupMass_nonneg _ _

theorem visitHead_all (hH : H ≤ lateB ℓ i) :
    visitHead ℓ H (allWords H) i = visitAt ℓ i := by
  ext w
  rw [mem_visitHead]
  refine ⟨And.left, fun hw => ⟨hw, ?_⟩⟩
  rw [mem_allWords, List.length_take, (mem_visitAt.mp hw).1, min_eq_left hH]

theorem visitHead_complement (hH : H ≤ lateB ℓ i) (V : Finset BWord) :
    visitHead ℓ H (allWords H \ V) i = visitAt ℓ i \ visitHead ℓ H V i := by
  ext w
  rw [mem_visitHead, mem_sdiff, mem_sdiff, mem_visitHead]
  by_cases hw : w ∈ visitAt ℓ i
  · have ht : w.take H ∈ allWords H := by
      rw [mem_allWords, List.length_take, (mem_visitAt.mp hw).1, min_eq_left hH]
    simp [hw, ht]
  · simp [hw]

theorem visitMass_all (hH : ∀ i ∈ Ioc m h, H ≤ lateB ℓ i) (y : ResidueGroup D) :
    visitMass D ℓ H (allWords H) m h y = ∑ i ∈ Ioc m h, groupMass D (visitAt ℓ i) y :=
  sum_congr rfl fun i hi => by rw [visitHead_all (hH i hi)]

theorem visitMass_complement_add (hH : ∀ i ∈ Ioc m h, H ≤ lateB ℓ i) (V : Finset BWord)
    (y : ResidueGroup D) :
    visitMass D ℓ H (allWords H \ V) m h y + visitMass D ℓ H V m h y =
      ∑ i ∈ Ioc m h, groupMass D (visitAt ℓ i) y := by
  rw [visitMass, visitMass, ← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [visitHead_complement (hH i hi)]
  exact sum_sdiff (f := fun w => bT D 0 w (fun _ => 1) y) (filter_subset _ _)

end CollatzLocal.Five
end
