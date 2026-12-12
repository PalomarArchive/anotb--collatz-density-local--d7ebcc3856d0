module

public import Level.Dyadic.Core
import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Character estimates for the two cuts

For the two-bit cut, centering the modular quotient gives a lower bound
on its distance from zero. For a general cut, an integer lift of the
binary inverse splits the ternary phase into a binary character and a
small real rotation.
-/

@[expose] public section
namespace CollatzLocal.Binary
open Finset CollatzPosDens CollatzPosDens.Level.FixedTime
open scoped Real

private theorem quarter_distance (s : ℕ) (b : ℤ) (ho : Odd b)
    (hb : 2 * |b| ≤ (3 : ℤ) ^ s) (x : ResidueGroup s) (hx : 4 * x = b) :
    (3 : ℤ)^s ≤ 8 * |x.valMinAbs| ∧ 2 * |x.valMinAbs| ≤ (3 : ℤ)^s := by
  constructor
  · have hd : (3 : ℤ)^s ∣ 4 * x.valMinAbs - b := by
      rw [← show ((3^s : ℕ) : ℤ) = 3^s by push_cast; rfl,
        ← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      exact sub_eq_zero.mpr hx
    have hl : (3 : ℤ)^s ≤ |4 * x.valMinAbs - b| := by
      by_contra! h
      have he := Int.eq_zero_of_abs_lt_dvd hd h
      obtain ⟨k, hk⟩ := ho
      omega
    have hu := abs_sub (4 * x.valMinAbs) b
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 4)] at hu
    linarith
  · have h := x.valMinAbs_mem_Ioc
    rw [Set.mem_Ioc] at h
    push_cast at h
    rw [← abs_of_pos (by norm_num : (0 : ℤ) < 2), ← abs_mul, abs_le]
    constructor <;> linarith

private theorem rotation_bound (t : ℝ) (hl : π / 4 ≤ |t|) (hu : |t| ≤ π) :
    ‖1 + Complex.exp (t * Complex.I)‖ ≤ (1.848 : ℝ) := by
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) hu hl
  rw [Real.cos_abs, Real.cos_pi_div_four] at hc
  have hs : Real.sqrt 2 ≤ 1.415 := by
    rw [Real.sqrt_le_iff]
    constructor <;> norm_num
  rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1.848),
      Complex.sq_norm, Complex.normSq_add, Complex.normSq_one, Complex.normSq_eq_norm_sq,
      Complex.norm_exp_ofReal_mul_I]
  rw [_root_.one_mul, Complex.conj_re, Complex.exp_ofReal_mul_I_re]
  linarith

/-- Two mixed two-bit words have separated phases for an odd centered numerator. -/
theorem short_phase (s : ℕ) (b : ℤ) (ho : Odd b) (hb : 2 * |b| ≤ (3 : ℤ) ^ s) :
    ‖1 + fxChar s ((b : ResidueGroup s) * ((2 : ResidueGroup s)⁻¹)^2)‖ ≤ (1.848 : ℝ) := by
  let x := (b : ResidueGroup s) * ((2 : ResidueGroup s)⁻¹)^2
  have hx : 4 * x = b := by
    dsimp [x]
    rw [mul_left_comm, show (4 : ResidueGroup s) = 2^2 by norm_num,
      two_pow_mul_inv_two_pow]
    exact _root_.mul_one _
  obtain ⟨hl, hu⟩ := quarter_distance s b ho hb x hx
  have hl' : (3 : ℝ)^s ≤ 8 * |(x.valMinAbs : ℝ)| := by exact_mod_cast hl
  have hu' : 2 * |(x.valMinAbs : ℝ)| ≤ (3 : ℝ)^s := by exact_mod_cast hu
  have he : fxChar s x = Complex.exp (((2 * π * x.valMinAbs / 3^s : ℝ) : ℂ) * Complex.I) := by
    rw [← ZMod.coe_valMinAbs x, fxChar_intCast, ZMod.coe_valMinAbs]
    push_cast
    congr 1
    ring
  change ‖1 + fxChar s x‖ ≤ _
  rw [he]
  apply rotation_bound
  · rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < 2 * π),
      abs_of_pos (by positivity : (0 : ℝ) < 3^s), le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hl' Real.pi_pos.le]
  · rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < 2 * π),
      abs_of_pos (by positivity : (0 : ℝ) < 3^s), div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hu' Real.pi_pos.le]

private theorem binary_lift (s h : ℕ) (V : ZMod (2 ^ h)) (hv : V * 3 ^ s = 1) :
    ∃ k : ℤ, (k : ResidueGroup s) = ((2 : ResidueGroup s)⁻¹)^h ∧
      (2 : ℤ)^h * k = 1 - (V.val : ℤ) * 3^s := by
  have hd : (2 : ℤ)^h ∣ 1 - (V.val : ℤ) * 3^s := by
    rw [← show ((2^h : ℕ) : ℤ) = 2^h by push_cast; rfl,
      ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    simp [hv]
  obtain ⟨k, hk⟩ := hd
  refine ⟨k, ?_, hk.symm⟩
  have hm := congrArg (fun t : ℤ => (t : ResidueGroup s)) hk
  push_cast at hm
  simp [three_pow_self_residueGroup] at hm
  apply (isUnit_two_residueGroup s |>.pow h).mul_right_inj.mp
  rw [two_pow_mul_inv_two_pow]
  exact hm.symm

private theorem phase_split (s h : ℕ) (b : ℤ) (m : ℕ)
    (V : ZMod (2 ^ h)) (hv : V * 3 ^ s = 1) :
    fxChar s ((b : ResidueGroup s) * (m : ResidueGroup s) * ((2 : ResidueGroup s)⁻¹)^h) =
      ZMod.stdAddChar ((-V * (b : ZMod (2^h))) * (m : ZMod (2^h))) *
      Complex.exp (Complex.I * ((2 * π * b / 3^s * (m / 2^h) : ℝ) : ℂ)) := by
  obtain ⟨k, hk, he⟩ := binary_lift s h V hv
  have h₁ : ((b * (m : ℤ) * k : ℤ) : ResidueGroup s) =
      (b : ResidueGroup s) * (m : ResidueGroup s) * ((2 : ResidueGroup s)⁻¹)^h := by
    push_cast
    rw [hk]
  have h₂ : ((-(V.val : ℤ) * b * m : ℤ) : ZMod (2^h)) =
      (-V * (b : ZMod (2^h))) * (m : ZMod (2^h)) := by
    simp
  have h₃ : (2 : ℂ)^h * k = 1 - (V.val : ℂ) * 3^s := by exact_mod_cast he
  rw [← h₁, ← h₂, fxChar_intCast, ZMod.stdAddChar_coe, ← Complex.exp_add]
  congr 1
  push_cast
  field_simp
  linear_combination ((b : ℂ) * m) * h₃

private theorem num_length_bound (w : BWord) : num w + 2^w.length ≤ 3^w.length := by
  induction w with
  | nil => simp [num]
  | cons b w ih =>
    cases b <;> simp only [num, List.length_cons, pow_succ] <;> omega

/-- Replacing the ternary character by a binary one costs only the angle
of the remaining real rotation. -/
theorem long_phase (s h : ℕ) (b : ℤ) (w : BWord) (hw : w.length = h)
    (V : ZMod (2 ^ h)) (hv : V * 3 ^ s = 1) :
    ‖fxChar s ((b : ResidueGroup s) * (num w : ResidueGroup s) * ((2 : ResidueGroup s)⁻¹)^h) -
      ZMod.stdAddChar ((-V * (b : ZMod (2^h))) * (num w : ZMod (2^h)))‖ ≤
      8 * |(b : ℝ)| / 3^s * (3/2 : ℝ)^h := by
  have hn : (num w : ℝ) ≤ 3^h := by
    have h₀ : num w ≤ 3^h := by
      rw [← hw]
      exact (Nat.le_add_right _ _).trans (num_length_bound w)
    exact_mod_cast h₀
  rw [phase_split s h b (num w) V hv, ← mul_sub_one, norm_mul, AddChar.norm_apply,
    _root_.one_mul]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_mul, abs_of_pos (by positivity : 0 < 2 * π),
    abs_of_pos (by positivity : (0 : ℝ) < 3^s), abs_of_nonneg (by positivity :
      (0 : ℝ) ≤ num w / 2^h), div_pow]
  gcongr
  linarith only [Real.pi_lt_four]

end CollatzLocal.Binary
end
