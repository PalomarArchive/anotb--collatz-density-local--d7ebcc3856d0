module

public import Level.Five.HeadCollision
public import Level.Five.HeadClip

/-!
# Entry-band cost after packing the heads

The first admissible conductor contributes a sum of inverse fifth powers.
The integral estimate and the dyadic collision bound give exactly the
coefficient used in the entry comparison before pairing with a parent.
-/

@[expose] public section

namespace CollatzLocal.Five.Entry

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime

variable {b : Band} {x : Stage}

theorem Band.Valid.head_depth (h : b.Valid x) :
    ∀ d ∈ Icc b.dmin b.dmax, d + 1158 ≤ b.m + 1 := by
  intro d hd
  have hmax := (mem_Icc.mp hd).2
  obtain ⟨_, _, _, _, _, _, _, _, _, hh, _⟩ := h
  omega

theorem Band.Valid.head_charge (h : b.Valid x) {V : Finset BWord}
    (hV : V ⊆ safeHeads ((2 : ℝ) ^ x.c) b.H) :
    ((0.00001 : ℝ) ^ 2 * ∑ d ∈ Icc b.dmin b.dmax, (1000 / ((b.m + 1 - d : ℕ) : ℝ)) ^ 5) *
      (∑ d ∈ Icc b.dmin b.dmax, residueAvg b.n (fun y => headDensity b.n b.H V d y ^ 2)) ≤
      (6716 + 7000 * (x.c : ℝ)) / 2616 * (0.00001 : ℝ) ^ 2 * b.integral := by
  refine (mul_le_mul_of_nonneg_left (head_collision_dyadic h.head_size hV _)
    (mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => by positivity))).trans ?_
  rw [mul_comm, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left h.integral_sum (by positivity)

end CollatzLocal.Five.Entry
end
