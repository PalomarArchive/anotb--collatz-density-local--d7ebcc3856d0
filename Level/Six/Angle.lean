module

public import Level.Six.AnglePhase
public import Mathlib.Algebra.Order.Chebyshev

/-!
# Averaged cost of the one-bit sign approximation

Cauchy–Schwarz in the following block reduces the error to a first
moment of the numerators. The skipped words contribute their half
moment, which decays by a fixed factor per bit.
-/

@[expose] public section
namespace CollatzLocal.Binary
open Finset CollatzPosDens CollatzPosDens.Level.FixedTime

private theorem angle_cons_inj : Function.Injective (fun p : Bool × BWord => p.1 :: p.2) := by
  intro p q h
  simp only [List.cons.injEq] at h
  exact Prod.ext h.1 h.2

/-- Summing the binary numerators gives mean normalized offset m/4. -/
theorem angle_num_sum (m : ℕ) :
    ∑ v ∈ allWords m, (num v : ℝ) = (2 : ℝ) ^ m * 2 ^ m * m / 4 := by
  induction m with
  | zero => simp [allWords, num]
  | succ m ih =>
    rw [allWords, sum_image (fun p _ q _ h => angle_cons_inj h), sum_product,
      Fintype.sum_bool, ← sum_add_distrib]
    calc
      _ = ∑ v ∈ allWords m, ((2 : ℝ) ^ m + 4 * num v) := by
        refine sum_congr rfl fun v hv => ?_
        rw [num, num, mem_allWords.mp hv]
        push_cast
        ring
      _ = _ := by
        rw [sum_add_distrib, sum_const, nsmul_eq_mul, card_allWords, ← mul_sum, ih, pow_succ]
        push_cast
        ring

private theorem angle_generating (k : ℕ) (x : ℝ) :
    ∑ w ∈ allWords k, x ^ ones w = (1 + x) ^ k := by
  induction k with
  | zero => simp [allWords]
  | succ k ih =>
    rw [allWords, sum_image (fun p _ q _ h => angle_cons_inj h), sum_product,
      Fintype.sum_bool, ← sum_add_distrib, pow_succ (1 + x), ← ih, sum_mul]
    refine sum_congr rfl fun w _ => ?_
    have ht : ones (true :: w) = ones w + 1 := by simp [ones]
    have hf : ones (false :: w) = ones w := by simp [ones]
    rw [ht, hf, pow_succ]
    ring

private theorem angle_root_pow {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    Real.sqrt (x ^ k) = Real.sqrt x ^ k := by
  rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), ← mul_pow,
    Real.mul_self_sqrt hx]

theorem angle_half_moment (k : ℕ) :
    ∑ w ∈ allWords k, Real.sqrt ((3 : ℝ) ^ ones w / 2 ^ k) ≤ (2 : ℝ) ^ k * 0.966 ^ k := by
  have h2 : 1.4142 ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  have h3 : Real.sqrt 3 ≤ 1.7321 := by
    rw [Real.sqrt_le_iff]
    constructor <;> norm_num
  have he : (1 + Real.sqrt 3) / Real.sqrt 2 ≤ 2 * 0.966 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [h2, h3]
  have hw (w : BWord) :
      Real.sqrt ((3 : ℝ) ^ ones w / 2 ^ k) = Real.sqrt 3 ^ ones w / Real.sqrt 2 ^ k := by
    rw [Real.sqrt_div (by positivity), angle_root_pow (by norm_num : (0 : ℝ) ≤ 3),
      angle_root_pow (by norm_num : (0 : ℝ) ≤ 2)]
  simp_rw [hw]
  rw [← sum_div, angle_generating, ← div_pow, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) he _

private theorem angle_block {s k m : ℕ} {a : ℤ} (ha : Odd a)
    (hb : 2 ^ (k + m) * |a| ≤ (3 : ℤ) ^ s) (j : ℕ) :
    ∑ v ∈ allWords m, ‖fxChar s (-((3 : ResidueGroup s) ^ j * (a : ResidueGroup s) *
        num v * 2⁻¹)) - (-1 : ℂ) ^ num v‖ ≤
      2 ^ m * Real.sqrt (2 * m) * Real.sqrt ((3 : ℝ) ^ j / 2 ^ k) := by
  let f (v : BWord) := ‖fxChar s (-((3 : ResidueGroup s) ^ j * (a : ResidueGroup s) *
    num v * 2⁻¹)) - (-1 : ℂ) ^ num v‖
  have hs : ∑ v ∈ allWords m, f v ^ 2 ≤
      8 * ((3 : ℝ) ^ j / 2 ^ k) / 2 ^ m * ∑ v ∈ allWords m, (num v : ℝ) := by
    rw [mul_sum]
    exact sum_le_sum fun v _ => angle_point_sq ha hb j (num v)
  have hc := sq_sum_le_card_mul_sum_sq (s := allWords m) (f := f)
  rw [card_allWords, Nat.cast_pow, Nat.cast_ofNat] at hc
  apply le_of_sq_le_sq _ (by positivity)
  refine hc.trans ((mul_le_mul_of_nonneg_left hs (by positivity : (0 : ℝ) ≤ 2 ^ m)).trans_eq ?_)
  rw [angle_num_sum, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  field_simp
  ring

/-- For every skipped word, compare the modular character to its sign,
and sum the errors with the original masses of both blocks. -/
theorem angle_error {s k m : ℕ} (hm : 1 ≤ m) {a : ℤ} (ha : Odd a)
    (hb : 2 ^ (k + m) * |a| ≤ (3 : ℤ) ^ s) :
    ∑ w ∈ allWords k, ∑ v ∈ allWords m,
      ‖fxChar s (-((3 : ResidueGroup s) ^ (ones w) * (a : ResidueGroup s) * num v * 2⁻¹)) -
        (-1 : ℂ) ^ (num v)‖ ≤
      (2 : ℝ) ^ k * 2 ^ m * (2 * Real.sqrt m * 0.966 ^ k) := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hr : Real.sqrt (2 * m) ≤ 2 * Real.sqrt m := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_right (by rw [Real.sqrt_le_iff]; norm_num)
      (Real.sqrt_pos.mpr hm').le
  refine (sum_le_sum (s := allWords k) fun w _ => angle_block ha hb (ones w)).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hr (by positivity : (0 : ℝ) ≤ 2 ^ m))
    (angle_half_moment k) (sum_nonneg fun _ _ => Real.sqrt_nonneg _) (by positivity)).trans_eq ?_
  ring

end CollatzLocal.Binary
end
