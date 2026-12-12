module

public import Level.Five.CompareBits
public import Level.Five.HeadBound
public import Level.Five.HeadClip
public import Level.Five.HeadCollision

/-!
# Consecutive conductor bands before the reset

The upper endpoint at which the shorter law disappears is an
endpoint of the partition. Below it the two cutoffs produce a
single interval test of the total. They cost two discarded sets.
-/

@[expose] public section
namespace CollatzLocal.Five.Entry

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime

variable {x : Stage} {b : Band} {D m : ℕ}

noncomputable def Stage.energyPrice (x : Stage) : ℝ :=
  ((6716 + 7000 * (x.c : ℝ)) / 2616) * (0.00001 : ℝ) ^ 2

noncomputable def Stage.change (x : Stage) (D : ℕ) : ResidueGroup D → ℝ :=
  joint D x.h x.B (x.B + x.B')

theorem Band.Valid.control (hv : b.Valid x) (hq : x.Q ≤ D) (hc : x.B + x.B' ≤ D) :
    BandBound b.m b.n (x.change D) (x.energyPrice * b.integral)
      ((b.cost x.h : ℝ) / 2 ^ x.c) := by
  have hn := hv.2.1.trans hq
  have hh := hv.2.2.2.2.1
  have hs := goodHeads_subset ((2 : ℝ) ^ x.c) b.H b.w
  rw [Stage.change, Stage.energyPrice, Band.cost]
  by_cases hm : b.m < x.h
  · rw [ite_eq_left hm] at hh ⊢
    have hle : b.n ≤ x.h := by
      rw [hv.2.2.1, ite_eq_left hm]
      exact min_le_left _ _
    have he := hv.goodHeads_sub_energy hn hh (Nat.le_add_right x.B x.B') hc
    have ht := band_of_head_pair hv.1.le hs hh (Nat.le_add_right x.B x.B') hc hv.head_omitted he
    refine (ht.congr (detail_joint_left hv.1.le hle _ _).symm).mono le_rfl ?_
    push_cast
    exact le_of_eq (by ring)
  · rw [ite_eq_right hm] at hh ⊢
    have he := hv.goodHeads_energy hn hh hc
    have ht := band_of_head hv.1.le hs hh hc hv.head_omitted he
    refine (ht.congr (detail_joint_right hv.1.le (le_of_not_gt hm) x.B _).symm).mono le_rfl ?_
    push_cast
    exact le_of_eq (by ring)

theorem Bands.control {bs : List Band} (h : Bands x m bs) (hq : x.Q ≤ D)
    (hc : x.B + x.B' ≤ D) :
    BandBound m x.Q (x.change D) (x.energyPrice * (bs.map Band.integral).sum)
      ((x.loss bs : ℝ) / 2 ^ x.c) := by
  induction bs generalizing m with
  | nil =>
    rw [Bands] at h
    rw [h]
    simpa only [Stage.loss, List.map_nil, List.sum_nil, Nat.cast_zero, zero_div, mul_zero]
      using BandBound.empty x.Q (x.change D)
  | cons b bs ih =>
    rw [Bands] at h
    obtain ⟨rfl, hv, ht⟩ := h
    have hb := (hv.control hq hc).join hv.1.le hv.2.1 (ih ht)
    simpa only [Stage.loss, List.map_cons, List.sum_cons, Nat.cast_add, add_div,
      mul_add] using hb

theorem Bands.parent {bs : List Band} (h : Bands x x.l bs) (ha : x.At) (hv : x.Valid)
    (hq : x.Q ≤ D) (hc : x.B + x.B' ≤ D) {t : ℕ} (ht : 1 ≤ t) :
    |weigh t (row5.fam x.j) (detail x.l x.Q (x.change D))| ≤
      √(x.eSq bs) * √(massAt t x.j) + x.K * ((x.loss bs : ℝ) / 2 ^ x.c) := by
  have hw : x.Windows := hv.2.2.2.2.2.2.2.2.2.2.2.1
  have hl := hw.2.2.2.2.2.1
  have hlq : x.l ≤ x.Q := hl.trans (Nat.le_add_right _ _)
  have hs := Early.spaced ht ha hv (Subset.refl _)
  have he := (h.control hq hc).test hlq hq hs (Nat.cast_nonneg _)
  simpa only [Stage.eSq, Stage.energyPrice, massAt, mul_assoc] using he

end CollatzLocal.Five.Entry
end
