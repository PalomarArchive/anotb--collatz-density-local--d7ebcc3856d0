module

public import Level.Five.BabyPoint
public import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Complex meaning of the integer estimates

The radial certificate is checked on the square of the Euclidean
norm. The update is multiplied by D² before the same test is applied.
-/

@[expose] public section

namespace CollatzLocal.Five.Baby

theorem D_pos : (0 : ℝ) < D := by norm_num [D]
theorem D_ne : (D : ℂ) ≠ 0 := by norm_num [D]

noncomputable def coord (x y : ℤ) : ℂ := (x : ℂ) + y * Complex.I

noncomputable def Point.val (p : Point) : ℂ := coord p.x p.y / D

theorem origin_val : origin.val = 0 := by simp [Point.val, origin, coord]

theorem start_val : start.val = 1 := by norm_num [Point.val, start, coord, D]

theorem Inside.norm {x y : ℤ} {b : ℕ} (h : Inside x y b) : ‖coord x y‖ ≤ (b : ℝ) := by
  have he : coord x y = ((x : ℝ) : ℂ) + ((y : ℝ) : ℂ) * Complex.I := by simp [coord]
  rw [he, Complex.norm_add_mul_I, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  simp only [sq]
  unfold Inside at h
  exact_mod_cast h

theorem Point.Valid.norm {p : Point} (h : p.Valid) : ‖p.val‖ ≤ (p.b : ℝ) / D := by
  rw [Point.val, Complex.norm_div, Complex.norm_natCast]
  exact div_le_div_of_nonneg_right h.1.norm D_pos.le

theorem Point.Valid.unit {p : Point} (h : p.Valid) : ‖p.val‖ ≤ 1 := by
  refine h.norm.trans ((div_le_iff₀ D_pos).mpr ?_)
  rw [one_mul]
  exact Nat.cast_le.mpr h.2

theorem Residual.bound {n : ℕ} {u z v w : Point} (h : Residual n u z v w) :
    ‖(u.val + z.val * v.val) - (n : ℂ) * w.val‖ ≤ (4 : ℝ) / D := by
  have he : coord (D * u.x + (z.x * v.x - z.y * v.y) - (n * D : ℕ) * w.x)
      (D * u.y + (z.x * v.y + z.y * v.x) - (n * D : ℕ) * w.y) =
      (D : ℂ) * coord u.x u.y + coord z.x z.y * coord v.x v.y -
        n * (D : ℂ) * coord w.x w.y := by
    unfold coord
    push_cast
    linear_combination -(z.y : ℂ) * v.y * Complex.I_sq
  unfold Residual at h
  have hu := h.norm
  rw [he] at hu
  have hd : (u.val + z.val * v.val) - (n : ℂ) * w.val =
      ((D : ℂ) * coord u.x u.y + coord z.x z.y * coord v.x v.y -
        n * (D : ℂ) * coord w.x w.y) / D ^ 2 := by
    unfold Point.val
    field_simp [D_ne]
  rw [hd, Complex.norm_div, Complex.norm_pow, Complex.norm_natCast]
  refine (div_le_div_of_nonneg_right hu (by positivity)).trans_eq ?_
  push_cast
  have hd' := D_pos
  field_simp

end CollatzLocal.Five.Baby
end
