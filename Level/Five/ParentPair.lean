module

public import Level.Five.BandBound
public import Level.Five.HeadCutDefs

/-!
# One and two windows as tests on the same parents

The ambient residue group can accommodate every bit word. The test
against the parents needs only the lowest digits on which it depends.
-/

@[expose] public section
namespace CollatzLocal.Five

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime

variable {U V W : Finset BWord} {H L D q j t : ℕ}

def concat (U V : Finset BWord) : Finset BWord :=
  (U ×ˢ V).image (fun p => p.1 ++ p.2)

theorem sum_concat {α : Type*} [AddCommMonoid α] (hU : U ⊆ allWords H)
    (V : Finset BWord) (f : BWord → α) :
    ∑ w ∈ concat U V, f w = ∑ u ∈ U, ∑ v ∈ V, f (u ++ v) := by
  rw [concat, sum_image, sum_product]
  rintro ⟨u, v⟩ huv ⟨x, z⟩ hxz he
  have hl : u.length = x.length :=
    (mem_allWords.mp (hU (mem_product.mp huv).1)).trans
      (mem_allWords.mp (hU (mem_product.mp hxz).1)).symm
  obtain ⟨rfl, rfl⟩ := List.append_inj (show u ++ v = x ++ z from he) hl
  rfl

theorem concat_words (hU : U ⊆ allWords H) (hV : V ⊆ allWords L) :
    concat U V ⊆ allWords (H + L) := by
  intro w hw
  obtain ⟨⟨u, v⟩, hh, rfl⟩ := mem_image.mp hw
  obtain ⟨hu, hv⟩ := mem_product.mp hh
  rw [mem_allWords, List.length_append, mem_allWords.mp (hU hu), mem_allWords.mp (hV hv)]

theorem concat_counts {q' : ℕ} (hU : ∀ u ∈ U, ones u ≤ q) (hV : ∀ v ∈ V, ones v ≤ q') :
    ∀ w ∈ concat U V, ones w ≤ q + q' := by
  intro w hw
  obtain ⟨⟨u, v⟩, hh, rfl⟩ := mem_image.mp hw
  rw [ones_append]
  exact Nat.add_le_add (hU u (mem_product.mp hh).1) (hV v (mem_product.mp hh).2)

theorem concat_mass (hU : U ⊆ allWords H) (V : Finset BWord) :
    bmass (concat U V) = bmass U * bmass V := by
  unfold bmass
  rw [sum_concat hU, sum_mul]
  exact sum_congr rfl fun _ _ => by simp only [mul_sum, List.length_append, pow_add, mul_inv]

theorem mass_full (H : ℕ) : bmass (allWords H) = 1 := by
  rw [bmass, sum_congr rfl (fun w hw => by rw [mem_allWords.mp hw]),
    sum_const, card_allWords, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  field_simp

theorem mass_complement (hV : V ⊆ allWords H) :
    bmass (allWords H \ V) = 1 - bmass V := by
  rw [← mass_full H]
  exact sum_sdiff_eq_sub hV

theorem fixed_words_counts (hV : V ⊆ allWords H) (h : H ≤ D) :
    ∀ v ∈ V, ones v ≤ D := fun _ hv =>
  (ones_le_length _).trans ((mem_allWords.mp (hV hv)).trans_le h)

theorem groupMass_mono (h : U ⊆ V) (D : ℕ) (y : ResidueGroup D) :
    groupMass D U y ≤ groupMass D V y :=
  sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => bT_nonneg (fun _ => zero_le_one) y)

theorem groupMass_lost (hV : V ⊆ allWords H) (h : H ≤ D) :
    residueAvg D (fun y => |groupMass D (allWords H) y - groupMass D V y|) = 1 - bmass V := by
  simp only [abs_of_nonneg (sub_nonneg.mpr (groupMass_mono hV D _))]
  rw [residueAvg_sub, groupMass_mean (fixed_words_counts (Subset.refl _) h),
    groupMass_mean (fixed_words_counts hV h), mass_full]

theorem weigh_word (t : ℕ) (w : BWord) (hV : ∀ v ∈ V, ones v ≤ D) :
    rawTerm t w * groupMass D V ((bsrc w t).num : ResidueGroup D) =
      ∑ v ∈ V, rawTerm t (w ++ v) := by
  rw [groupMass, mul_sum]
  refine sum_congr rfl fun v hv => ?_
  rw [rawTerm_append, bT_intCast (by simpa using hV v hv), mul_one]
  by_cases hw : BValid t w
  · have he : ((bsrc w t).num : ℚ) = bsrc w t := (Rat.den_eq_one_iff _).mp hw
    rw [he]
    rfl
  · simp only [rawTerm, ite_eq_right hw, zero_mul]

theorem weigh_words (t : ℕ) (W : Finset BWord) (hV : ∀ v ∈ V, ones v ≤ D) :
    weigh t W (groupMass D V) = ∑ w ∈ W, ∑ v ∈ V, rawTerm t (w ++ v) :=
  sum_congr rfl fun w _ => weigh_word t w hV

theorem block_subset (σ : Sched) (j : ℕ) : σ.blk j ⊆ allWords (σ.B j) :=
  filter_subset _ _

theorem block_counts (σ : Sched) (j : ℕ) (hq : σ.dmaxB j ≤ q) :
    ∀ w ∈ σ.blk j, ones w ≤ q := fun _ hw => (Sched.mem_blk.mp hw).2.2.trans hq

theorem weigh_one (t j : ℕ) (h : row5.dmaxB (j + 1) ≤ D) :
    weigh t (row5.fam j) (groupMass D (row5.blk (j + 1))) = massAt t (j + 1) := by
  rw [weigh_words _ _ (block_counts _ _ h), massAt, family_sum]

theorem weigh_two (t j : ℕ) (h : row5.dmaxB (j + 1) + row5.dmaxB (j + 2) ≤ D) :
    weigh t (row5.fam j)
        (groupMass D (concat (row5.blk (j + 1)) (row5.blk (j + 2)))) =
      massAt t (j + 2) := by
  have hc := concat_counts (block_counts row5 (j + 1) le_rfl) (block_counts row5 (j + 2) le_rfl)
  rw [weigh_words _ _ (fun v hv => (hc v hv).trans h), massAt, family_sum, family_sum]
  refine sum_congr rfl fun w _ => ?_
  rw [sum_concat (block_subset _ _)]
  simp only [List.append_assoc]

end CollatzLocal.Five
end
