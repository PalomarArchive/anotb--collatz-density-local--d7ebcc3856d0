module

public import Level.Dyadic.Core
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Sign and real rotation at one binary inverse

An odd integer times the modular half contributes one minus sign.
The remaining real angle can be estimated before averaging over words.
-/

@[expose] public section
namespace CollatzLocal.Binary
open CollatzPosDens
open scoped Real

private theorem angle_lift (s : ℕ) :
    ∃ l : ℤ, (l : ResidueGroup s) = 2⁻¹ ∧ 2 * l = (3 : ℤ) ^ s + 1 := by
  obtain ⟨t, ht⟩ := (show Odd (3 : ℤ) from ⟨1, rfl⟩).pow (n := s)
  have hl : 2 * (t + 1) = (3 : ℤ) ^ s + 1 := by omega
  refine ⟨t + 1, ?_, hl⟩
  have he := congrArg (fun z : ℤ => (z : ResidueGroup s)) hl
  push_cast at he
  apply (isUnit_two_residueGroup s).mul_right_inj.mp
  rw [ZMod.mul_inv_of_unit _ (isUnit_two_residueGroup s)]
  simpa [three_pow_self_residueGroup] using he

theorem angle_phase (s : ℕ) {b : ℤ} (ho : Odd b) (n : ℕ) :
    fxChar s ((b : ResidueGroup s) * n * 2⁻¹) =
      (-1 : ℂ) ^ n * Complex.exp (Complex.I * ((π * (b : ℝ) * n / 3 ^ s : ℝ) : ℂ)) := by
  obtain ⟨l, hl, hd⟩ := angle_lift s
  have hc : ((b * (n : ℤ) * l : ℤ) : ResidueGroup s) =
      (b : ResidueGroup s) * n * 2⁻¹ := by
    push_cast
    rw [hl]
  have hs : Complex.exp (n * ((b : ℂ) * (π * Complex.I))) = (-1 : ℂ) ^ n := by
    rw [Complex.exp_nat_mul, Complex.exp_int_mul, Complex.exp_pi_mul_I, ho.neg_one_zpow]
  have hq : (2 : ℂ) * l = 3 ^ s + 1 := by exact_mod_cast hd
  rw [← hc, fxChar_intCast, ← hs, ← Complex.exp_add]
  congr 1
  push_cast
  field_simp
  linear_combination ((b : ℂ) * n) * hq

private theorem angle_sq (s : ℕ) {b : ℤ} (ho : Odd b) (n : ℕ) :
    ‖fxChar s ((b : ResidueGroup s) * n * 2⁻¹) - (-1 : ℂ) ^ n‖ ^ 2 ≤
      8 * (|(b : ℝ)| / 3 ^ s) * n := by
  have htwo : ‖fxChar s ((b : ResidueGroup s) * n * 2⁻¹) - (-1 : ℂ) ^ n‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    simp [AddChar.norm_apply]
    norm_num
  have harg : ‖fxChar s ((b : ResidueGroup s) * n * 2⁻¹) - (-1 : ℂ) ^ n‖ ≤
      4 * (|(b : ℝ)| / 3 ^ s) * n := by
    rw [angle_phase s ho n, ← mul_sub_one, norm_mul, norm_pow, norm_neg, norm_one,
      one_pow, one_mul]
    refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
    have hn : |(n : ℝ)| = n := abs_of_nonneg (Nat.cast_nonneg n)
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_of_pos Real.pi_pos,
      hn, abs_of_pos (by positivity : (0 : ℝ) < 3 ^ s)]
    calc
      _ = π * (|(b : ℝ)| / 3 ^ s) * n := by ring
      _ ≤ _ := by gcongr; exact Real.pi_lt_four.le
  rw [sq]
  exact (mul_le_mul htwo harg (norm_nonneg _) (by norm_num)).trans_eq (by ring)

/-- The squared perturbation is linear in the block numerator. -/
theorem angle_point_sq {s k m : ℕ} {a : ℤ} (ha : Odd a)
    (hb : 2 ^ (k + m) * |a| ≤ (3 : ℤ) ^ s) (j n : ℕ) :
    ‖fxChar s (-((3 : ResidueGroup s) ^ j * (a : ResidueGroup s) * n * 2⁻¹)) -
      (-1 : ℂ) ^ n‖ ^ 2 ≤ 8 * ((3 : ℝ) ^ j / 2 ^ k) / 2 ^ m * n := by
  have ha' : Odd (-(3 ^ j * a)) := ((show Odd (3 : ℤ) from ⟨1, rfl⟩).pow.mul ha).neg
  have h := angle_sq s ha' n
  rw [Int.cast_neg, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, neg_mul, neg_mul,
    Int.cast_neg, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, abs_neg, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < 3 ^ j)] at h
  have hc : |(a : ℝ)| / 3 ^ s ≤ 1 / 2 ^ (k + m) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm]
    exact_mod_cast hb
  refine h.trans ?_
  calc
    _ = 8 * (3 : ℝ) ^ j * (|(a : ℝ)| / 3 ^ s) * n := by ring
    _ ≤ 8 * (3 : ℝ) ^ j * (1 / 2 ^ (k + m)) * n := by gcongr
    _ = _ := by rw [pow_add]; ring

end CollatzLocal.Binary
end
