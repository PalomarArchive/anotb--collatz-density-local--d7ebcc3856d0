module

public import Level.Dyadic.Short
public import Level.Six.AnglePhase
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Two mixed suffixes after a binary skip

The common factor two leaves one modular inverse in the phase difference.
Its sign is negative and the real error is linear in the skipped multiplier.
The mean multiplier is a power of two by the binomial theorem.
-/

@[expose] public section
namespace CollatzLocal.Binary
open Finset CollatzPosDens CollatzPosDens.Level.FixedTime
open scoped Real

/-- The average absolute packet mass is at most seven tenths of the full mass. -/
theorem pair_sign {s k : ℕ} {a : ℤ} (ha : Odd a) (hb : 2 ^ (k + 2) * |a| ≤ (3 : ℤ) ^ s) :
    (∑ w ∈ allWords k, totalWeight s 2 (3 ^ (ones w) * (2 * (a : ResidueGroup s)))) ≤
      0.7 * ((2 : ℝ) ^ k * 2 ^ 2) := by
  have hphase (b : ℤ) (ho : Odd b) :
      ‖1 + fxChar s ((b : ResidueGroup s) * 2⁻¹)‖ ≤ 3.2 * (|(b : ℝ)| / 3 ^ s) := by
    have he := angle_phase s ho 1
    simp only [Nat.cast_one, mul_one, pow_one, neg_one_mul] at he
    rw [he, ← sub_eq_add_neg, norm_sub_rev]
    refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos Real.pi_pos,
      abs_of_pos (by positivity : (0 : ℝ) < 3 ^ s), mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith only [Real.pi_lt_d2]) (by positivity)
  have hcenter : |(a : ℝ)| / 3 ^ s ≤ 1 / 2 ^ (k + 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm]
    exact_mod_cast hb
  have hterm (j : ℕ) :
      totalWeight s 2 (3 ^ j * (2 * (a : ResidueGroup s))) ≤
        2 + 3.2 * (1 / 2 ^ (k + 2)) * (3 : ℝ) ^ j := by
    have he : -(3 ^ j * (2 * (a : ResidueGroup s)) * (2⁻¹) ^ 2) =
        ((-(3 ^ j * a) : ℤ) : ResidueGroup s) * 2⁻¹ := by
      push_cast
      calc _ = -(3 ^ j * (a : ResidueGroup s)) * 2⁻¹ * (2 * 2⁻¹) := by ring
        _ = _ := by rw [ZMod.mul_inv_of_unit _ (isUnit_two_residueGroup s), mul_one]
    have ho : Odd (-(3 ^ j * a)) := ((show Odd (3 : ℤ) from ⟨1, rfl⟩).pow.mul ha).neg
    rw [short_total, he]
    refine add_le_add le_rfl ((hphase _ ho).trans ?_)
    rw [Int.cast_neg, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, abs_neg, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 3 ^ j)]
    calc _ = 3.2 * (|(a : ℝ)| / 3 ^ s) * 3 ^ j := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcenter
        (by norm_num)) (by positivity)
  have hsum (n : ℕ) : ∑ w ∈ allWords n, (3 : ℝ) ^ ones w = 4 ^ n := by
    induction n with
    | zero => simp [allWords]
    | succ n ih =>
      have hinj : Function.Injective (fun p : Bool × BWord => p.1 :: p.2) := by
        intro p q h
        simp only [List.cons.injEq] at h
        exact Prod.ext h.1 h.2
      rw [allWords, sum_image (fun p _ q _ h => hinj h), sum_product, Fintype.sum_bool,
        ← sum_add_distrib, pow_succ (4 : ℝ), ← ih, sum_mul]
      refine sum_congr rfl fun w _ => ?_
      have ht : ones (true :: w) = ones w + 1 := by simp [ones]
      have hf : ones (false :: w) = ones w := by simp [ones]
      rw [ht, hf, pow_succ]
      ring
  refine (sum_le_sum (s := allWords k) fun w _ => hterm (ones w)).trans_eq ?_
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, card_allWords, Nat.cast_pow, Nat.cast_ofNat,
    ← mul_sum, hsum, pow_add, show (4 : ℝ) ^ k = 2 ^ k * 2 ^ k by rw [← mul_pow]; norm_num]
  field_simp
  ring

end CollatzLocal.Binary
end
