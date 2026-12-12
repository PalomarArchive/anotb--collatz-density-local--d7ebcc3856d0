module

public import Level.FixedTime.Transfer

/-!
# Completing a binary family by a fixed number of bits

The suffix length determines the split uniquely. Consequently all
suffix choices preserve the fair mass, even for heads of varying length.
-/

@[expose] public section
namespace CollatzLocal.Five
open Finset CollatzPosDens.Level.FixedTime

def extend (V : Finset BWord) (L : ℕ) : Finset BWord :=
  (V ×ˢ allWords L).image (fun p => p.1 ++ p.2)

variable {H L : ℕ} {V W : Finset BWord} {u : BWord}

theorem mem_extend :
    u ∈ extend V L ↔ ∃ w ∈ V, ∃ v ∈ allWords L, w ++ v = u := by
  rw [extend, mem_image]
  constructor
  · rintro ⟨⟨w, v⟩, hwv, rfl⟩
    exact ⟨w, (mem_product.mp hwv).1, v, (mem_product.mp hwv).2, rfl⟩
  · rintro ⟨w, hw, v, hv, rfl⟩
    exact ⟨(w, v), mem_product.mpr ⟨hw, hv⟩, rfl⟩

theorem extend_mono (h : V ⊆ W) (L : ℕ) : extend V L ⊆ extend W L := by
  intro u hu
  obtain ⟨w, hw, v, hv, rfl⟩ := mem_extend.mp hu
  exact mem_extend.mpr ⟨w, h hw, v, hv, rfl⟩

theorem mem_extend_iff (hV : V ⊆ allWords H) :
    u ∈ extend V L ↔ u ∈ allWords (H + L) ∧ u.take H ∈ V := by
  constructor
  · intro hu
    obtain ⟨w, hw, v, hv, rfl⟩ := mem_extend.mp hu
    have hw' := mem_allWords.mp (hV hw)
    rw [mem_allWords, List.length_append, hw', mem_allWords.mp hv, List.take_left' hw']
    exact ⟨rfl, hw⟩
  · rintro ⟨hu, hw⟩
    exact mem_extend.mpr ⟨_, hw, u.drop H, mem_allWords.mpr (by
      rw [List.length_drop, mem_allWords.mp hu, Nat.add_sub_cancel_left]),
      List.take_append_drop _ _⟩

theorem extend_subset (hV : V ⊆ allWords H) (L : ℕ) : extend V L ⊆ allWords (H + L) :=
  fun _ hu => ((mem_extend_iff hV).mp hu).1

theorem extend_allWords (H L : ℕ) : extend (allWords H) L = allWords (H + L) := by
  refine Subset.antisymm (extend_subset (Subset.refl _) L) fun u hu => ?_
  refine (mem_extend_iff (Subset.refl _)).mpr ⟨hu, mem_allWords.mpr ?_⟩
  rw [List.length_take, mem_allWords.mp hu, min_eq_left (Nat.le_add_right H L)]

theorem extend_zero (V : Finset BWord) : extend V 0 = V := by
  ext u
  simp [mem_extend, allWords]

theorem extend_complement (hV : V ⊆ allWords H) (L : ℕ) :
    extend (allWords H \ V) L = allWords (H + L) \ extend V L := by
  ext u
  rw [mem_extend_iff (sdiff_subset : allWords H \ V ⊆ allWords H), mem_sdiff, mem_sdiff,
    mem_extend_iff hV]
  by_cases h : u ∈ allWords (H + L)
  · have ht : u.take H ∈ allWords H := mem_allWords.mpr (by
      rw [List.length_take, mem_allWords.mp h, min_eq_left (Nat.le_add_right H L)])
    simp [h, ht]
  · simp [h]

theorem sum_extend {α : Type*} [AddCommMonoid α] (V : Finset BWord) (L : ℕ) (f : BWord → α) :
    ∑ u ∈ extend V L, f u = ∑ w ∈ V, ∑ v ∈ allWords L, f (w ++ v) := by
  rw [extend, sum_image, sum_product]
  rintro ⟨w, v⟩ hwv ⟨x, t⟩ hxt he
  have hv : v.length = L := mem_allWords.mp (mem_product.mp hwv).2
  have ht : t.length = L := mem_allWords.mp (mem_product.mp hxt).2
  have hl := congrArg List.length (show w ++ v = x ++ t from he)
  rw [List.length_append, List.length_append, hv, ht] at hl
  obtain ⟨rfl, rfl⟩ := List.append_inj (show w ++ v = x ++ t from he) (Nat.add_right_cancel hl)
  rfl

theorem bmass_extend (V : Finset BWord) (L : ℕ) : bmass (extend V L) = bmass V := by
  rw [bmass, sum_extend, bmass]
  refine sum_congr rfl fun w _ => ?_
  rw [sum_congr rfl (fun v hv => by rw [List.length_append, mem_allWords.mp hv]),
    sum_const, card_allWords, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, pow_add]
  field_simp

end CollatzLocal.Five
end
