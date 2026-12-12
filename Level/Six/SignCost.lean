module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Scalar bound for the last-bit sign estimate

Reserve 192 bits plus an eighth of the length. The remaining count
controls the inverse square root. Each further reserved bit absorbs
the polynomial growth in the exponential error.
-/

@[expose] public section
namespace CollatzLocal.Binary

/-- A linear upper bound up to the cap, by factoring the difference of fifth powers. -/
private theorem sign_fifth {y : ℝ} (hl : 9 / 8 ≤ y) (hu : y ≤ 6) :
    y ^ 5 ≤ 0.942 ^ 2 * (1792 * y - 1984) := by
  have h1 : 1 ≤ y := by linarith only [hl]
  have h2 : (9 / 8 : ℝ) ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ (by norm_num) hl 2
  have h3 : 1 ≤ y ^ 3 := one_le_pow₀ h1
  have h4 : 0 ≤ y ^ 4 := by positivity
  have h : 1590 ≤ 1296 + 216*y + 36*y^2 + 6*y^3 + y^4 := by
    linarith only [hl, h2, h3, h4]
  have hd := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hu)
  linarith only [hd, hl]

private theorem sign_initial : (0.966 : ℝ) ^ 223 ≤ 1 / 2000 := by
  calc
    _ ≤ (0.966 : ℝ) ^ (20 * 11) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by decide)
    _ = ((0.966 : ℝ) ^ 20) ^ 11 := pow_mul _ _ _
    _ ≤ (0.501 : ℝ) ^ 11 := pow_le_pow_left₀ (by positivity) (by norm_num) 11
    _ ≤ 1 / 2000 := by norm_num

private theorem phase_mono (h : ℝ) {m M y Y : ℝ} (hm : m ≤ M) (hM : 0 ≤ M)
    (hy : 0 ≤ y) (hyY : y ≤ Y) :
    4 * m * h ^ 2 * y ^ 5 ≤ 4 * M * h ^ 2 * Y ^ 5 :=
  mul_le_mul (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hm (by norm_num)) (sq_nonneg h))
    (pow_le_pow_left₀ hy hyY 5) (by positivity) (by positivity)

/-- At an increment of eight the two polynomial factors grow by at most
33/32 and (289/288)^5, respectively. -/
private theorem phase_step (h : ℝ) {x : ℝ} (hx : 256 ≤ x) :
    4 * (x + 8) * (h * 0.966) ^ 2 * (1 + (x + 8) / 2048) ^ 5 ≤
      4 * x * h ^ 2 * (1 + x / 2048) ^ 5 := by
  have hx0 : 0 ≤ x := by linarith only [hx]
  calc
    _ ≤ 4 * (33 / 32 * x) * (h * 0.966) ^ 2 * (289 / 288 * (1 + x / 2048)) ^ 5 :=
      phase_mono _ (by linarith only [hx]) (by positivity) (by positivity)
        (by linarith only [hx])
    _ = (0.966 ^ 2 * (33 / 32) * (289 / 288) ^ 5) *
        (4 * x * h ^ 2 * (1 + x / 2048) ^ 5) := by ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) (by norm_num)

private theorem sign_phase (r : ℕ) :
    4 * (256 + 8 * (r : ℝ)) * ((0.966 : ℝ) ^ (223 + r)) ^ 2 *
      (1 + (256 + 8 * (r : ℝ)) / 2048) ^ 5 ≤ (0.025 : ℝ) ^ 2 := by
  induction r with
  | zero =>
    simp only [Nat.cast_zero, mul_zero, add_zero]
    have he := pow_le_pow_left₀ (by positivity) sign_initial 2
    calc
      _ ≤ 4 * 256 * ((1 : ℝ) / 2000) ^ 2 * (1 + 256 / 2048) ^ 5 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by norm_num))
          (by positivity)
      _ ≤ _ := by norm_num
  | succ r ih =>
    rw [Nat.cast_succ, show 223 + r.succ = (223 + r) + 1 by omega,
      pow_succ (0.966 : ℝ) (223 + r),
      show 256 + 8 * ((r : ℝ) + 1) = (256 + 8 * (r : ℝ)) + 8 by ring]
    have hx : 256 ≤ 256 + 8 * (r : ℝ) := le_add_of_nonneg_right (by positivity)
    exact (phase_step _ hx).trans ih

private theorem sign_combine {p q z : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hz : 0 ≤ z)
    (h₁ : p ^ 2 * z ≤ 0.942 ^ 2) (h₂ : q ^ 2 * z ≤ 0.025 ^ 2) :
    (p + q) ^ 2 * z ≤ 0.97 ^ 2 := by
  have h₃ : p * Real.sqrt z ≤ 0.942 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [mul_pow, Real.sq_sqrt hz]
    exact h₁
  have h₄ : q * Real.sqrt z ≤ 0.025 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [mul_pow, Real.sq_sqrt hz]
    exact h₂
  have h : (p + q) * Real.sqrt z ≤ 0.97 := by
    rw [add_mul]
    linarith only [h₃, h₄]
  have hs := pow_le_pow_left₀ (by positivity) h 2
  rwa [mul_pow, Real.sq_sqrt hz] at hs

/-- Choice of the two lengths for cancellation by the last-bit sign. -/
theorem sign_cost {n : ℕ} (hn : 256 ≤ n) :
    ∃ k m : ℕ, n = k + m ∧ 1 ≤ m ∧
      (1 / Real.sqrt m + 2 * Real.sqrt m * (0.966 : ℝ) ^ k) ^ 2 *
        (min 6 (1 + (n : ℝ) / 2048)) ^ 5 ≤ (0.97 : ℝ) ^ 2 := by
  let k := 192 + n / 8
  let m := n - k
  let r := k - 223
  let y := min 6 (1 + (n : ℝ) / 2048)
  have hm : 32 ≤ m := by unfold m k; omega
  have he : n = k + m := by unfold m k; omega
  have hm0 : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hn' : (256 : ℝ) ≤ n := by exact_mod_cast hn
  have hy : 9 / 8 ≤ y := le_min (by norm_num) (by linarith only [hn'])
  have hy0 : 0 ≤ y := by linarith only [hy]
  have hy' : y ≤ 1 + (n : ℝ) / 2048 := min_le_right _ _
  refine ⟨k, m, he, by omega, sign_combine (by positivity) (by positivity)
    (pow_nonneg hy0 5) ?_ ?_⟩
  · have hnm : 7 * (n : ℝ) ≤ 8 * ((m : ℝ) + 192) := by
      exact_mod_cast (show 7 * n ≤ 8 * (m + 192) by unfold m k; omega)
    rw [div_pow, one_pow, Real.sq_sqrt hm0.le, div_mul_eq_mul_div, one_mul, div_le_iff₀ hm0]
    exact (sign_fifth hy (min_le_left _ _)).trans
      (mul_le_mul_of_nonneg_left (by linarith only [hnm, hy']) (by norm_num))
  · have hk : k = 223 + r := by unfold r k; omega
    have hnr : (n : ℝ) ≤ 256 + 8 * (r : ℝ) := by
      exact_mod_cast (show n ≤ 256 + 8 * r by unfold r k; omega)
    have hmn : (m : ℝ) ≤ n := by exact_mod_cast (show m ≤ n by omega)
    rw [mul_pow, mul_pow, Real.sq_sqrt hm0.le, show (2 : ℝ) ^ 2 = 4 by norm_num, hk]
    have hM : 0 ≤ 256 + 8 * (r : ℝ) := (Nat.cast_nonneg n).trans hnr
    have hY : y ≤ 1 + (256 + 8 * (r : ℝ)) / 2048 :=
      hy'.trans (add_le_add le_rfl (div_le_div_of_nonneg_right hnr (by norm_num)))
    exact (phase_mono _ (hmn.trans hnr) hM hy0 hY).trans (sign_phase r)

end CollatzLocal.Binary
end
