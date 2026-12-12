module

public import Level.Five.BabyCheck
public import Level.Five.BabyNorm
public import Level.Five.BabyRoot
import CollatzPosDens.Transfer.S02DyadicReduction

/-!
# Certified phases for all three depths

The approximate powers of the first character gain at most nine units
of error at each multiplication. Multiplication by 41 represents a binary
inverse modulo each power of three dividing 81.
-/

@[expose] public section

namespace CollatzLocal.Five.Baby

open CollatzPosDens

private theorem product_error {a b c d : ℂ} (ha : ‖a‖ = 1) (hd : ‖d‖ ≤ 1) :
    ‖a * b - c * d‖ ≤ ‖b - d‖ + ‖a - c‖ := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (a * d) _).trans ?_
  rw [← mul_sub, ← sub_mul, norm_mul, norm_mul, ha, one_mul]
  exact add_le_add le_rfl (mul_le_of_le_one_right (norm_nonneg _) hd)

theorem phase_accuracy {r : ℕ} (hr : r < 81) :
    ‖fxChar 4 (r : ResidueGroup 4) - (phase r).val‖ ≤ r * ((9 : ℝ) / D) := by
  induction r with
  | zero => simp [phase_zero, start_val]
  | succ r ih =>
    obtain ⟨hv, hp⟩ := phase_step (show r < 80 by omega)
    have hx : ‖fxChar 4 1 - root.val‖ ≤ (5 : ℝ) / D := by
      simpa only [root, Point.val, coord, D, Int.cast_ofNat, Nat.cast_ofNat] using root_close
    have hh := hp.bound
    rw [origin_val, zero_add, Nat.cast_one, one_mul] at hh
    rw [Nat.cast_succ, add_comm (r : ResidueGroup 4), AddChar.map_add_eq_mul]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (root.val * (phase r).val) _).trans ?_
    refine (add_le_add ((product_error (AddChar.norm_apply _ _) hv.unit).trans
      (add_le_add (ih (by omega)) hx)) hh).trans_eq ?_
    rw [Nat.cast_succ]
    ring

private theorem half_eq {d : ℕ} (hd : d ≤ 4) : (2 : ResidueGroup d)⁻¹ = 41 := by
  have h : (3 : ResidueGroup d) ^ 4 = 0 := by
    rw [show 4 = d + (4 - d) by omega, pow_add, three_pow_self_residueGroup, zero_mul]
  apply (isUnit_two_residueGroup d).mul_right_inj.mp
  rw [ZMod.mul_inv_of_unit _ (isUnit_two_residueGroup d)]
  calc
    _ = 3 ^ 4 + (1 : ResidueGroup d) := by rw [h, zero_add]
    _ = _ := by ring

theorem lifted {d : ℕ} (hd : d ≤ 4) (u : ℕ) :
    fxChar d (u : ResidueGroup d) =
      fxChar 4 ((3 ^ (4 - d) * u % 81 : ℕ) : ResidueGroup 4) := by
  rw [show 81 = (3 : ℕ) ^ 4 by decide, ZMod.natCast_mod, fxChar_natCast, fxChar_natCast]
  have he : (3 : ℂ) ^ 4 = 3 ^ (4 - d) * 3 ^ d := by
    rw [← pow_add, Nat.sub_add_cancel hd]
  congr 1
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, he]
  field_simp

noncomputable def turn (d : ℕ) (x : ResidueGroup d) (t i : ℕ) : ℂ :=
  fxChar d (-(3 ^ i * (x * ((2 : ResidueGroup d)⁻¹) ^ (t + 1))))

theorem turn_norm (d : ℕ) (x : ResidueGroup d) (t i : ℕ) : ‖turn d x t i‖ = 1 :=
  AddChar.norm_apply _ _

theorem turn_error {d : ℕ} (hd : d ≤ 4) {x : ResidueGroup d} {a : ℕ}
    (hx : x = -(a : ResidueGroup d)) (t i : ℕ) :
    ‖turn d x t i - (phase (index d a t i)).val‖ ≤ (720 : ℝ) / D := by
  have h : turn d x t i = fxChar 4 (index d a t i : ResidueGroup 4) := by
    rw [turn, hx, half_eq hd, neg_mul, mul_neg, neg_neg, index, ← lifted hd]
    push_cast
    rfl
  have hi : index d a t i < 81 := Nat.mod_lt _ (by decide)
  have hr : (index d a t i : ℝ) ≤ 80 := by exact_mod_cast (show index d a t i ≤ 80 by omega)
  rw [h]
  refine (phase_accuracy hi).trans ?_
  refine (mul_le_mul_of_nonneg_right hr (by positivity : (0 : ℝ) ≤ 9 / D)).trans_eq ?_
  ring

end CollatzLocal.Five.Baby
end
