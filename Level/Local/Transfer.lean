module

public import Level.Local.Data

/-!
# Fixed-time transfer with a quadratic mixing profile

Adapted from Level.FixedTime.Transfer.lemma0. The new input is the
oscillation bound at the smaller conductor. The mass deficit and all
projections are unchanged.
-/

@[expose] public section
open Finset
namespace CollatzPosDens.Level.FixedTime

structure Sched.Engine7 (σ : Sched) : Prop extends σ.Good7 where
  smooth : Smooth7

theorem transfer7 (hmix : Smooth7) {V : Finset BWord} (hV : BPrefixFree V) {k Q m : ℕ}
    (hk : 2 ^ 54 ≤ k) (hVQ : ∀ v ∈ V, k + ones v ≤ Q) (hm : 2 ^ 54 ≤ m) (hmQ : m ≤ Q) :
    residueAvg Q (fun y => |∑ v ∈ V, bT Q k v (refDensity k) y -
        refDensity m (residueReduction hmQ y)|) ≤
      mix7 k + mix7 m + (1 - bmass V) := by
  have hdQ : ∀ v ∈ V, ones v ≤ Q := fun v hv => le_of_add_le_right (hVQ v hv)
  have hkd : ∀ v ∈ V, k ≤ Q - ones v := fun v hv => by have := hVQ v hv; omega
  have hb1 : bmass V ≤ 1 := bmass_le_one hV
  have hMk : 0 ≤ mix7 k := by unfold mix7; positivity
  set D : BWord → ResidueGroup Q → ℝ := fun v y => bT Q k v (refDensity k) y -
      bT Q (Q - ones v) v (refDensity (Q - ones v)) y with hD
  have hpt : ∀ y, |∑ v ∈ V, bT Q k v (refDensity k) y - refDensity m (residueReduction hmQ y)| ≤
      ∑ v ∈ V, |D v y| + (refDensity Q y -
        ∑ v ∈ V, bT Q (Q - ones v) v (refDensity (Q - ones v)) y) +
        |refDensity Q y - refDensity m (residueReduction hmQ y)| := by
    intro y
    have hP := sum_bT_refDensity_le hV hdQ y
    have e : ∑ v ∈ V, bT Q k v (refDensity k) y - refDensity m (residueReduction hmQ y) =
        ∑ v ∈ V, D v y + (∑ v ∈ V, bT Q (Q - ones v) v (refDensity (Q - ones v)) y -
          refDensity Q y) + (refDensity Q y - refDensity m (residueReduction hmQ y)) := by
      simp only [hD, sum_sub_distrib]
      ring
    rw [e]
    have h1 := abs_sum_le_sum_abs (fun v => D v y) V
    have h2 := abs_add_three (∑ v ∈ V, D v y)
      (∑ v ∈ V, bT Q (Q - ones v) v (refDensity (Q - ones v)) y - refDensity Q y)
      (refDensity Q y - refDensity m (residueReduction hmQ y))
    have h3 := abs_of_nonpos (show ∑ v ∈ V, bT Q (Q - ones v) v (refDensity (Q - ones v)) y -
      refDensity Q y ≤ 0 by linarith)
    linarith
  have hE1 : residueAvg Q (fun y => ∑ v ∈ V, |D v y|) ≤ bmass V * mix7 k := by
    rw [residueAvg_sum, bmass, sum_mul]
    refine sum_le_sum fun v hv => ?_
    have hdv : (Q - ones v) + ones v ≤ Q := by have := hdQ v hv; omega
    have eD : (fun y => |D v y|) = fun y => |bT Q (Q - ones v) v
        (refDensity k ∘ residueReduction (hkd v hv) - refDensity (Q - ones v)) y| := by
      funext y
      have h1 := congrFun (bT_comp_reduction (hkd v hv) hdv (refDensity k)) y
      have h2 := congrFun (bT_sub (Q := Q) (k := Q - ones v) v
        (refDensity k ∘ residueReduction (hkd v hv)) (refDensity (Q - ones v))) y
      simp only [hD]
      rw [h1, h2]
      rfl
    rw [eD, residueAvg_abs_bT hdv]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    simpa only [abs_sub_comm, Pi.sub_apply, Function.comp_apply] using
      hmix hk (hkd v hv)
  have hE2 : residueAvg Q (fun y => refDensity Q y -
      ∑ v ∈ V, bT Q (Q - ones v) v (refDensity (Q - ones v)) y) = 1 - bmass V := by
    rw [residueAvg_sub, residueAvg_refDensity, residueAvg_sum_bT_refDensity V hdQ]
  have hE3 := hmix hm hmQ
  have hX := mul_le_mul_of_nonneg_right hb1 hMk
  calc _ ≤ residueAvg Q (fun y => ∑ v ∈ V, |D v y| + (refDensity Q y -
          ∑ v ∈ V, bT Q (Q - ones v) v (refDensity (Q - ones v)) y) +
          |refDensity Q y - refDensity m (residueReduction hmQ y)|) := residueAvg_mono hpt
    _ = residueAvg Q (fun y => ∑ v ∈ V, |D v y|) + residueAvg Q (fun y => refDensity Q y -
          ∑ v ∈ V, bT Q (Q - ones v) v (refDensity (Q - ones v)) y) +
          residueAvg Q (fun y => |refDensity Q y - refDensity m (residueReduction hmQ y)|) := by
        rw [residueAvg_add, residueAvg_add]
    _ ≤ _ := by
        rw [hE2]
        linarith

end CollatzPosDens.Level.FixedTime
end
