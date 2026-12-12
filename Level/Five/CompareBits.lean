module

public import Level.Five.ParentPair

/-!
# Differences of complete binary laws

At levels up to the upper count of the shorter block use a difference
of laws. Above that count the shorter projected law disappears.
The statement keeps the retained mean square separate from the
probability of omitting the head.
-/

@[expose] public section

namespace CollatzLocal.Five
open Finset CollatzPosDens CollatzPosDens.Level.FixedTime

variable {D H B C m n h : ℕ} {V : Finset BWord} {R E : ℝ}

noncomputable def bits (D L : ℕ) : ResidueGroup D → ℝ := groupMass D (allWords L)

/-- The longer law minus the shorter law completed uniformly above h. -/
noncomputable def joint (D h B C : ℕ) (y : ResidueGroup D) : ℝ :=
  bits D C y - proj h (bits D B) y

theorem mean_abs_sub (f g : ResidueGroup D → ℝ) :
    residueAvg D (fun y => |f y - g y|) ≤
      residueAvg D (fun y => |f y|) + residueAvg D (fun y => |g y|) := by
  rw [← residueAvg_add]
  exact residueAvg_mono (fun y => abs_sub _ _)

theorem mean_abs_diff (f g f' g' : ResidueGroup D → ℝ) :
    residueAvg D (fun y => |(f y - g y) - (f' y - g' y)|) ≤
      residueAvg D (fun y => |f y - f' y|) + residueAvg D (fun y => |g y - g' y|) := by
  rw [← residueAvg_add]
  refine residueAvg_mono fun y => ?_
  rw [sub_sub_sub_comm]
  exact abs_sub _ _

theorem extended_loss (hV : V ⊆ allWords H) (hb : H ≤ B) (hD : B ≤ D) :
    residueAvg D (fun y => |bits D B y - groupMass D (extend V (B - H)) y|) =
      bmass (allWords H \ V) := by
  have hu : extend V (B - H) ⊆ allWords B := by
    simpa only [Nat.add_sub_of_le hb] using extend_subset hV (B - H)
  rw [bits, groupMass_lost hu hD, bmass_extend, mass_complement hV]

theorem detail_joint_left (hmn : m ≤ n) (hh : n ≤ h) (B C : ℕ) :
    detail m n (joint D h B C) = detail m n (fun y => bits D C y - bits D B y) := by
  unfold joint
  rw [detail_sub, detail_sub, detail_proj, min_eq_left (hmn.trans hh), min_eq_left hh]

theorem detail_joint_right (hmn : m ≤ n) (hh : h ≤ m) (B C : ℕ) :
    detail m n (joint D h B C) = detail m n (bits D C) := by
  unfold joint
  rw [detail_sub, detail_proj, min_eq_right hh, min_eq_right (hh.trans hmn)]
  ext
  simp [detail]

theorem band_of_head (hmn : m ≤ n) (hV : V ⊆ allWords H)
    (hb : H ≤ B) (hD : B ≤ D) (hr : bmass (allWords H \ V) ≤ R)
    (he : residueAvg D (fun y => detail m n (groupMass D (extend V (B - H))) y ^ 2) ≤ E) :
    BandBound m n (bits D B) E (2 * R) :=
  BandBound.of_detail hmn _ _ he ((extended_loss hV hb hD).trans_le hr)

theorem band_of_head_pair (hmn : m ≤ n) (hV : V ⊆ allWords H)
    (hb : H ≤ B) (hc : B ≤ C) (hD : C ≤ D) (hr : bmass (allWords H \ V) ≤ R)
    (he : residueAvg D (fun y => detail m n (fun z =>
        groupMass D (extend V (C - H)) z - groupMass D (extend V (B - H)) z) y ^ 2) ≤ E) :
    BandBound m n (fun y => bits D C y - bits D B y) E (2 * (R + R)) := by
  refine BandBound.of_detail hmn _ _ he ?_
  exact (mean_abs_diff _ _ _ _).trans
    (add_le_add ((extended_loss hV (hb.trans hc) hD).trans_le hr)
      ((extended_loss hV hb (hc.trans hD)).trans_le hr))

end CollatzLocal.Five
end
