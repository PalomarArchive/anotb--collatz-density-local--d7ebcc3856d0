module

public import Level.Six.BandDiscard
public import CollatzPosDens.Mixing.MxShSliceConvolution
public import CollatzPosDens.Mixing.MxShSlicesDisjoint
public import CollatzPosDens.Mixing.MxSubmassUnion
public import CollatzPosDens.Mixing.MxSubmassLe
public import CollatzPosDens.Mixing.MxAvgContraction

/-!
# The retained part of the reference law

Sum the unconditioned tail convolution over all retained counts. The
probability estimate for excluded heads now gives the full discarded
mass, including words exhausted before the cut.
-/

@[expose] public section

open Finset

namespace CollatzPosDens.Band6

open scoped ENNReal

noncomputable def tailMass (b d : ℕ) (x : ResidueGroup b) : ℝ :=
  (tailLaw b (d - 1) (depth b) x).toReal

noncomputable def piece (b d : ℕ) (x : ResidueGroup b) : ℝ :=
  ∑ y, gamma b d y * tailMass b d (x - y)

noncomputable def retained (b : ℕ) : ResidueGroup b → ℝ :=
  ∑ d ∈ degrees b, piece b d

noncomputable def errMass (b : ℕ) (x : ResidueGroup b) : ℝ :=
  (refLaw b x).toReal - retained b x

private theorem piece_eq {b d : ℕ} (hb : 54000000 ≤ b) (hd : d ∈ degrees b)
    (x : ResidueGroup b) :
    piece b d x =
      ∑ j ∈ range (shJ b + 1), (subMass b (mxShSlice b d j) x).toReal := by
  obtain ⟨hd1, hdb, -⟩ := degree_bounds hb hd
  simp only [piece, gamma_eq_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [subMass_mxShSlice_eq_sum hd1 hdb j x, ENNReal.toReal_sum
    fun y _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (tailLaw_ne_top _ _ _ _)]
  refine sum_congr rfl fun y _ => ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal
    (by exact_mod_cast shHeadMeasure_nonneg b d j y)]
  rfl

theorem errMass_nonneg {b : ℕ} (hb : 54000000 ≤ b) (x : ResidueGroup b) :
    0 ≤ errMass b x := by
  let I := degrees b ×ˢ range (shJ b + 1)
  let V (p : ℕ × ℕ) := mxShSlice b p.1 p.2
  have hdisj : (I : Set (ℕ × ℕ)).PairwiseDisjoint V := by
    rintro ⟨d, j⟩ _ ⟨e, k⟩ _ hne
    exact disjoint_mxShSlice_shRetainedHeads hne
  have hlen : ∀ p, V p ⊆ {w : Word | w.length = b} := fun _ _ hw => length_of_mem_mxShSlice hw
  have hsub : (⋃ p ∈ I, V p) ⊆ {w : Word | w.length = b} := by
    intro w hw
    obtain ⟨p, _, hp⟩ := Set.mem_iUnion₂.1 hw
    exact hlen p hp
  have he : retained b x = (subMass b (⋃ p ∈ I, V p) x).toReal := by
    rw [subMass_biUnion_finset b I hdisj, ENNReal.toReal_sum
      fun p _ => subMass_ne_top_of_subset_length b (hlen p) x, retained, Finset.sum_apply]
    unfold I
    rw [sum_product]
    exact sum_congr rfl fun _ hd => piece_eq hb hd x
  rw [errMass, he, sub_nonneg]
  exact ENNReal.toReal_mono (refLaw_ne_top b x) (subMass_le_refLaw b hsub x)

private theorem sum_piece (b d : ℕ) :
    ∑ x, piece b d x = ∑ y, gamma b d y := by
  unfold piece
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [← mul_sum, ← Equiv.sum_comp (Equiv.addRight y)]
  simp only [Equiv.coe_addRight, add_sub_cancel_right, tailMass]
  rw [← ENNReal.toReal_sum fun x _ => tailLaw_ne_top _ _ _ x, sum_tailLaw_eq_one,
    ENNReal.toReal_one, mul_one]

theorem sum_retained (b : ℕ) :
    ∑ x, retained b x = ((2 : ℝ) ^ depth b)⁻¹ * #(kept b (degrees b)) := by
  simp only [retained, Finset.sum_apply]
  rw [sum_comm]
  simp_rw [sum_piece]
  exact sum_sum_gamma b (degrees b)

private theorem sum_abs_errMass {b : ℕ} (hb : 54000000 ≤ b) :
    ∑ x, |errMass b x| ≤ 9 / (b : ℝ) ^ 2 := by
  simp_rw [abs_of_nonneg (errMass_nonneg hb _), errMass]
  rw [sum_sub_distrib, sum_retained, ← ENNReal.toReal_sum fun x _ => refLaw_ne_top b x,
    sum_refLaw, ENNReal.toReal_one]
  exact discard hb

/-- Projection of the discarded part costs at most twice its mass. -/
theorem error_l1 {a b : ℕ} (hb : 54000000 ≤ b) (hab : a ≤ b) :
    ∑ x, |errMass b x - fiberAvg hab (errMass b) x| ≤ 18 / (b : ℝ) ^ 2 := by
  have h := sum_abs_errMass hb
  have hp := (sum_abs_fiberAvg_le hab (errMass b)).trans h
  refine (sum_le_sum fun x _ => abs_sub (errMass b x) (fiberAvg hab (errMass b) x)).trans ?_
  rw [sum_add_distrib]
  exact (add_le_add h hp).trans_eq (by ring)

end CollatzPosDens.Band6
end
