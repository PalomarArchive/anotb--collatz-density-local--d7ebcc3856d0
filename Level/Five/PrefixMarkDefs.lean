module

public import CollatzPosDens.Characters.FxCharacterSum
public import CollatzPosDens.Mixing.MxDftReduction

/-!
# A mark on the exact geometric total

The character uses the sign convention of `refLawDft`. During a binary cut
the ambient ring stays fixed and the number of remaining letters decreases.
-/

@[expose] public section
namespace CollatzLocal.Five.Marked
open CollatzPosDens

/-- One test of the total, common to all paths. -/
def Bounded (f : ℕ → ℂ) : Prop := ∀ n, ‖f n‖ ≤ 1

def shift (t : ℕ) (f : ℕ → ℂ) (n : ℕ) : ℂ := f (t + n)

theorem Bounded.shift {f : ℕ → ℂ} (hf : Bounded f) (t : ℕ) : Bounded (shift t f) :=
  fun n => hf (t + n)

@[simp] theorem shift_zero (f : ℕ → ℂ) : shift 0 f = f := by
  funext n
  simp [shift]

@[simp] theorem shift_shift (t u : ℕ) (f : ℕ → ℂ) :
    shift u (shift t f) = shift (t + u) f := by
  funext n
  simp only [shift, Nat.add_assoc]

noncomputable def term (s : ℕ) (x : ResidueGroup s) (f : ℕ → ℂ) (w : Word) : ℂ :=
  ((2 : ℂ) ^ w.valSum)⁻¹ * fxChar s (-(dyadicRed s ⟨off w, off_mem_dyadicRationals w⟩ * x)) *
    f w.valSum

/-- Marked expectation of `d` letters in the residue ring at depth `s`. -/
noncomputable def core (s d : ℕ) (x : ResidueGroup s) (f : ℕ → ℂ) : ℂ :=
  ∑' w : {w : Word | w.length = d}, term s x f w

noncomputable def dft (s : ℕ) (x : ResidueGroup s) (f : ℕ → ℂ) : ℂ :=
  core s s x f

/-- A simultaneous bound on all primitive frequencies and all bounded marks. -/
def Bound (s : ℕ) (C : ℝ) : Prop :=
  ∀ x : ResidueGroup s, IsUnit x → ∀ f : ℕ → ℂ, Bounded f → ‖dft s x f‖ ≤ C

/-- The continuation after `t` bits with `j` ones, used only for `j < s`. -/
noncomputable def continuation (s t j : ℕ) (x : ResidueGroup s) (f : ℕ → ℂ) : ℂ :=
  core s (s - j) (3 ^ j * (x * ((2 : ResidueGroup s)⁻¹) ^ t)) (shift t f)

theorem dft_one (s : ℕ) (x : ResidueGroup s) :
    dft s x (fun _ => 1) = refLawDft s x := by
  simp only [dft, core, term, mul_one, refLawDft_eq_tsum_off]

@[simp] theorem core_zero (s : ℕ) (x : ResidueGroup s) (f : ℕ → ℂ) :
    core s 0 x f = f 0 := by
  rw [core, tsum_eq_single (⟨[], rfl⟩ : {w : Word | w.length = 0})]
  · have h : (⟨off [], off_mem_dyadicRationals []⟩ : dyadicRationals) = 0 :=
      Subtype.ext (by simp)
    rw [term, h, map_zero]
    simp
  · rintro ⟨w, hw⟩ hn
    exact (hn (Subtype.ext (List.length_eq_zero_iff.mp hw))).elim

theorem core_reduce (d j : ℕ) (x : ResidueGroup (d + j)) (f : ℕ → ℂ) :
    core (d + j) d (3 ^ j * x) f =
      dft d (residueReduction (Nat.le_add_right d j) x) f := by
  unfold dft core
  refine tsum_congr fun w => ?_
  rw [term, term, mul_left_comm _ (3 ^ j), ← mul_neg, fxChar_three_pow_mul,
    map_neg (residueReduction _), map_mul (residueReduction _), residueReduction_dyadicRed]

theorem continuation_eq {s j : ℕ} (hj : j ≤ s) (t : ℕ) (x : ResidueGroup s) (f : ℕ → ℂ) :
    continuation s t j x f =
      dft (s - j) (residueReduction (Nat.sub_le s j) (x * ((2 : ResidueGroup s)⁻¹) ^ t))
        (shift t f) := by
  have h (d : ℕ) (he : d + j = s) (hle : d ≤ s) :
      core s d (3 ^ j * (x * ((2 : ResidueGroup s)⁻¹) ^ t)) (shift t f) =
        dft d (residueReduction hle (x * ((2 : ResidueGroup s)⁻¹) ^ t)) (shift t f) := by
    subst s
    exact core_reduce d j _ _
  exact h _ (Nat.sub_add_cancel hj) (Nat.sub_le s j)

theorem unit_shift {s : ℕ} {x : ResidueGroup s} (hx : IsUnit x) (t : ℕ) :
    IsUnit (x * ((2 : ResidueGroup s)⁻¹) ^ t) := by
  have h : IsUnit ((2 : ResidueGroup s) ^ t * 2⁻¹ ^ t) := by
    rw [two_pow_mul_inv_two_pow]
    exact isUnit_one
  exact hx.mul (isUnit_of_mul_isUnit_right h)

theorem Bound.continuation_le {s j : ℕ} {C : ℝ} (h : Bound (s - j) C)
    (hj : j ≤ s) (t : ℕ) {x : ResidueGroup s} (hx : IsUnit x) {f : ℕ → ℂ} (hf : Bounded f) :
    ‖continuation s t j x f‖ ≤ C := by
  rw [continuation_eq hj]
  exact h _ ((unit_shift hx t).map _) _ (hf.shift t)

end CollatzLocal.Five.Marked
end
