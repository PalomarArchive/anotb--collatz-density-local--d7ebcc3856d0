module

public import Level.Five.EarlyBands
public import Level.Five.CompareLoss
public import Level.Five.EarlyClip
public import Level.Five.EstimateBridge

/-!
# Propagation to the reset

At each earlier stage compare two successive masses at the joint
precision of the two blocks. Summing the losses from the projected
cutoffs and the bit windows gives the error used by the integer
recursion in EntryPrice.
-/

@[expose] public section

namespace CollatzLocal.Five

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime

namespace Entry

variable {x : Stage}

theorem Stage.levels (ha : x.At) (hv : x.Valid) :
    row5.B (x.j + 1) = x.B ∧ row5.B (x.j + 2) = x.B' ∧
      row5.dminB (x.j + 1) = x.l ∧ row5.dmaxB (x.j + 1) = x.h ∧
      row5.dmaxB (x.j + 1) + row5.dmaxB (x.j + 2) = x.Q := by
  obtain ⟨_, _, hb, hr, hb', hr'⟩ := ha
  have hj := hv.1
  have hj' : x.j + 1 ≤ 95 := by omega
  rw [show x.j + 2 = x.j + 1 + 1 by rfl]
  unfold Sched.dminB Sched.dmaxB winLo winHi Stage.l Stage.Q Stage.h
  rw [row5_block, row5_block, row5_radius hj.le, row5_radius hj', ← hb, ← hb', ← hr, ← hr']
  omega

theorem Stage.count (ha : x.At) (hv : x.Valid) {bs : List Band} (h : Bands x x.l bs)
    {t : ℕ} (ht : 1 ≤ t) :
    |massAt t (x.j + 2) - massAt t (x.j + 1)| ≤
      √(x.eSq bs) * √(massAt t x.j) + x.f bs := by
  have hw : x.Windows := hv.2.2.2.2.2.2.2.2.2.2.2.1
  have hl := hw.2.2.2.2.2.1
  have hh : x.h ≤ x.Q := Nat.le_add_right _ _
  have hq : x.Q ≤ x.B + x.B' := by
    have hp : x.Packing := hv.2.2.2.2.2.2.2.2.2.2.2.2
    have := hp.1
    omega
  obtain ⟨hu, hv', hmin, hmax, hsum⟩ := Stage.levels ha hv
  have hU : row5.blk (x.j + 1) ⊆ allWords x.B :=
    hu ▸ block_subset row5 (x.j + 1)
  have hV : row5.blk (x.j + 2) ⊆ allWords x.B' :=
    hv' ▸ block_subset row5 (x.j + 2)
  have hlow : ∀ w ∈ row5.blk (x.j + 1), x.l ≤ ones w := fun _ hw =>
    hmin.symm.trans_le (Sched.mem_blk.mp hw).2.1
  have hUV := concat_counts (block_counts row5 (x.j + 1) le_rfl)
    (block_counts row5 (x.j + 2) le_rfl)
  rw [hsum] at hUV
  have hpair := weigh_two_windows hU hV (block_counts _ _ hmax.le) hlow hUV le_rfl hl hh hq
    (Early.spaced ht ha hv (Subset.refl _)) (Nat.cast_nonneg _)
  rw [weigh_one _ _ (hmax.trans_le (hh.trans hq)), weigh_two _ _ (hsum.trans_le hq)] at hpair
  have htail := mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left (Early.first_loss hv.1)
      (by norm_num : (0 : ℝ) ≤ 4)) (Early.second_loss hv.1))
        (Nat.cast_nonneg (α := ℝ) x.K)
  refine hpair.trans ((add_le_add (h.parent ha hv hq le_rfl ht) htail).trans ?_)
  unfold Stage.f Early.err
  exact le_of_eq (by ring)

end Entry

theorem early_comparison {t : ℕ} (ht : 1 ≤ t) : EntryComparison (massAt t) :=
  fun _ _ ha hv h => Entry.Stage.count ha hv h ht

theorem early_estimate : EarlyEstimate :=
  fun _ _ ho _ => early_comparison ho.pos

theorem seeded_mass :
    ∃ t : ℕ, FourRoute.Trace 1 t 5791673 3752023969 ∧ Odd t ∧
      0.14 ≤ massAt t 96 ∧ massAt t 95 ≤ 2 * massAt t 96 := by
  obtain ⟨t, h, hs, _, m, hratio⟩ := selected_entry early_estimate
  exact ⟨t, h, hs.odd, m, hratio⟩

end CollatzLocal.Five
end
