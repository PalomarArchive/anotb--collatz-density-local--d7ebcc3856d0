module

public import Level.Six.Potential

/-!
# Deleting a block at fixed total precision

After a prefix with `d` ones, the reference law has precision `L - d`.
The pointwise deficit of any prefix-free continuation is nonnegative,
and its mean is the missing binary mass. Packing at each prefix count
turns this mean into a bound at a single integer target.
-/

@[expose] public section
namespace CollatzPosDens.Level.FixedTime.Sched

open Finset

variable {σ : Sched}

private noncomputable def deficit (Q : ℕ) (V : Finset BWord) (y : ResidueGroup Q) : ℝ :=
  refDensity Q y - ∑ v ∈ V, bT Q (Q - ones v) v (refDensity (Q - ones v)) y

private theorem deficit_avg {Q : ℕ} {V : Finset BWord} (hV : BPrefixFree V)
    (hQ : ∀ v ∈ V, ones v ≤ Q) :
    residueAvg Q (fun y => |deficit Q V y|) = 1 - bmass V := by
  have habs : (fun y => |deficit Q V y|) = deficit Q V :=
    funext fun y => abs_of_nonneg (sub_nonneg.mpr (sum_bT_refDensity_le hV hQ y))
  rw [habs]
  unfold deficit
  rw [residueAvg_sub, residueAvg_refDensity, residueAvg_sum_bT_refDensity V hQ]

/-- Exact loss at one prefix, including invalid prefixes. -/
private theorem delete_term (t L : ℕ) (w : BWord) (V : Finset BWord)
    (hQ : ∀ v ∈ V, ones v ≤ L - ones w) :
    bterm (L - ones w) (t : ℚ) w -
        ∑ v ∈ V, bterm (L - ones (w ++ v)) (t : ℚ) (w ++ v) =
      if BValid (t : ℚ) w then
        (bwt w : ℝ) * deficit (L - ones w) V ((bsrc w t).num : ResidueGroup (L - ones w))
      else 0 := by
  have happ (v : BWord) : bterm (L - ones (w ++ v)) (t : ℚ) (w ++ v) =
      if BValid (t : ℚ) w then
        (bwt w : ℝ) * bterm (L - ones w - ones v) (bsrc w t) v else 0 := by
    rw [ones_append, ← Nat.sub_sub]
    have h := bterm_append (L - ones w - ones v) (t : ℤ) w v
    push_cast at h
    exact h
  simp only [happ]
  by_cases hw : BValid (t : ℚ) w
  · obtain ⟨z, hz⟩ := bvalid_iff_exists_int.mp hw
    simp only [ite_eq_left hw]
    have he : ∑ v ∈ V, bterm (L - ones w - ones v) (bsrc w t) v =
        ∑ v ∈ V, bT (L - ones w) (L - ones w - ones v) v
          (refDensity (L - ones w - ones v)) (z : ResidueGroup (L - ones w)) := by
      rw [hz]
      refine sum_congr rfl fun v hv => ?_
      rw [bT_intCast (Nat.sub_add_cancel (hQ v hv)).le]
      rfl
    rw [← mul_sum, he, bterm, ite_eq_left hw, hz, Rat.num_intCast, deficit, mul_sub]
  · simp only [bterm, ite_eq_right hw, sum_const_zero, sub_zero]

/-- The continuation may depend on the number of ones in the prefix.
This covers both the next scheduled block and a capped first-hit family. -/
theorem delete_family6 (hσ : σ.Engine6) {t : ℕ} (ht : 1 ≤ t) (j L : ℕ)
    (hL : σ.dmaxF j ≤ L) (hp : 3 ^ L * 2 ^ 40 ≤ 2 ^ σ.S j)
    (V : ℕ → Finset BWord)
    (hV : ∀ d, σ.dminF j ≤ d → d ≤ σ.dmaxF j → BPrefixFree (V d))
    (hQ : ∀ d, σ.dminF j ≤ d → d ≤ σ.dmaxF j → ∀ v ∈ V d, ones v ≤ L - d)
    {B : ℝ} (hB : 0 ≤ B)
    (hmiss : ∀ d, σ.dminF j ≤ d → d ≤ σ.dmaxF j → 1 - bmass (V d) ≤ B) :
    0 ≤ σ.varMass j L t -
      ∑ w ∈ σ.fam j, ∑ v ∈ V (ones w), bterm (L - ones (w ++ v)) (t : ℚ) (w ++ v) ∧
    σ.varMass j L t -
      (∑ w ∈ σ.fam j, ∑ v ∈ V (ones w), bterm (L - ones (w ++ v)) (t : ℚ) (w ++ v)) ≤
      (3 / 4 + 2 ^ (-39 : ℤ)) * σ.W j * B := by
  let Q := fun d => L - d
  let f : ∀ d, ResidueGroup (Q d) → ℝ := fun d => deficit (Q d) (V d)
  have hdiff : σ.varMass j L t -
      (∑ w ∈ σ.fam j, ∑ v ∈ V (ones w), bterm (L - ones (w ++ v)) (t : ℚ) (w ++ v)) =
      ∑ w ∈ σ.fam j, (if BValid (t : ℚ) w then
        (bwt w : ℝ) * |f (ones w) ((bsrc w t).num : ResidueGroup (Q (ones w)))| else 0) := by
    rw [varMass, ← sum_sub_distrib]
    refine sum_congr rfl fun w hw => ?_
    obtain ⟨-, lo, hi, -⟩ := mem_fam6 hσ hw
    have hnn (y : ResidueGroup (Q (ones w))) : 0 ≤ f (ones w) y :=
      sub_nonneg.mpr (sum_bT_refDensity_le (hV _ lo hi) (hQ _ lo hi) y)
    rw [abs_of_nonneg (hnn _)]
    exact delete_term t L w _ (hQ _ lo hi)
  rw [hdiff]
  constructor
  · refine sum_nonneg fun w _ => ?_
    split
    · exact mul_nonneg (Rat.cast_nonneg.mpr (bwt_pos _).le) (abs_nonneg _)
    · exact le_rfl
  · refine pack6 hσ ht j Q f hB ?_ ?_
    · intro d _ hi
      change 3 ^ (L - d + d) * 2 ^ 40 ≤ _
      rwa [Nat.sub_add_cancel (hi.trans hL)]
    · intro d lo hi
      exact (deficit_avg (hV d lo hi) (hQ d lo hi)).trans_le (hmiss d lo hi)

/-- At fixed total precision, deleting the next block increases the potential
by at most the packed mass of the omitted words. -/
theorem delete_block6 (hσ : σ.Engine6) {t : ℕ} (ht : 1 ≤ t) (j L : ℕ)
    (hL : σ.dmaxF (j + 1) ≤ L) (hp : 3 ^ L * 2 ^ 40 ≤ 2 ^ σ.S j) :
    0 ≤ σ.varMass j L t - σ.varMass (j + 1) L t ∧
    σ.varMass j L t - σ.varMass (j + 1) L t ≤
      (3 / 4 + 2 ^ (-39 : ℤ)) * σ.W j * (1 - bmass (σ.blk (j + 1))) := by
  have hd : σ.dmaxF j + σ.dmaxB (j + 1) ≤ L := by
    simpa only [dmaxF, sum_range_succ] using hL
  have hpre : BPrefixFree (σ.blk (j + 1)) :=
    bPrefixFree_of_length fun _ hv => (mem_blk.mp hv).1
  have he : σ.varMass (j + 1) L t =
      ∑ w ∈ σ.fam j, ∑ v ∈ σ.blk (j + 1),
        bterm (L - ones (w ++ v)) (t : ℚ) (w ++ v) := by
    rw [varMass, fam, sum_image, sum_product]
    rintro ⟨w, v⟩ hw ⟨w', v'⟩ hw' h
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe] at hw hw'
    have hl : w.length = w'.length := by rw [fam_length hw.1, fam_length hw'.1]
    obtain ⟨rfl, rfl⟩ := List.append_inj (show w ++ v = w' ++ v' from h) hl
    rfl
  rw [he]
  refine delete_family6 hσ ht j L (by omega) hp (fun _ => σ.blk (j + 1))
    (fun _ _ _ => hpre) ?_ (sub_nonneg.mpr (bmass_le_one hpre)) (fun _ _ _ => le_rfl)
  intro d _ hi v hv
  have := (mem_blk.mp hv).2.2
  omega

end CollatzPosDens.Level.FixedTime.Sched
end
