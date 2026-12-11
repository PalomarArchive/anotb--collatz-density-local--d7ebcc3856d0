module

public import Level.Route.Defs

/-!
# Size of a signed block and its carry

Both entries in a block lie in the same nonnegative interval. After
summing the blocks we cancel the common binary scale before comparing
the carry with the available extra digits.
-/

@[expose] public section

open Finset

namespace Route

private theorem entry_bound {L e : ℕ} {a : ℕ → ℕ} (he : e ≤ L)
    (ha : ∀ j < 60, a (j + 1) ≤ L) :
    0 ≤ (2 : ℤ) ^ e + tail a ∧ (2 : ℤ) ^ e + tail a ≤ 2 ^ (L + 128) := by
  have hs : (∑ j ∈ range 60, (3 : ℤ) ^ (j + 1) * 2 ^ a (j + 1)) ≤
      60 * (3 ^ 61 * (2 : ℤ) ^ L) := by
    calc
      _ ≤ ∑ _j ∈ range 60, (3 : ℤ) ^ 61 * 2 ^ L := by
        refine sum_le_sum fun j hj => ?_
        have hj' := mem_range.mp hj
        exact mul_le_mul (pow_le_pow_right₀ (by norm_num) (by omega : j + 1 ≤ 61))
          (pow_le_pow_right₀ (by norm_num) (ha j hj')) (by positivity) (by positivity)
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_ofNat]
  have hx : (2 : ℤ) ^ e ≤ 2 ^ L := pow_le_pow_right₀ (by norm_num) he
  have hy : (1 : ℤ) ≤ 2 ^ L := one_le_pow₀ (by norm_num)
  unfold tail
  constructor
  · exact add_nonneg (by positivity)
      (add_nonneg (sum_nonneg fun _ _ => by positivity) (by positivity))
  · rw [pow_add]
    linarith only [hs, hx, hy]

private theorem abs_diff_bound {x y B : ℤ} (hx : 0 ≤ x ∧ x ≤ B) (hy : 0 ≤ y ∧ y ≤ B) :
    |x - y| ≤ B := by
  rw [abs_le]
  omega

/-- A pair of admissible entries costs at most 128 further binary places. -/
theorem block_mag {n : ℕ} {e f : ℕ} (he : e ≤ bits n + period) (hf : f ≤ bits n + period)
    {a b : ℕ → ℕ} (ha : ∀ j < 60, a (j + 1) ≤ bits n) (hb : ∀ j < 60, b (j + 1) ≤ bits n) :
    |((2 : ℤ) ^ e + tail a) - (2 ^ f + tail b)| ≤ (2 : ℤ) ^ (bits n + period + 128) := by
  exact abs_diff_bound
    (entry_bound he fun j hj => (ha j hj).trans (Nat.le_add_right _ _))
    (entry_bound hf fun j hj => (hb j hj).trans (Nat.le_add_right _ _))

private theorem modulus_bound (n : ℕ) : (P n : ℤ) ≤ (2 : ℤ) ^ (bits n) := by
  have hn : n - 1 ≤ 5 * (30 * w n) := by unfold w; omega
  have he : 8 * (30 * w n) = bits n := by unfold bits width; omega
  unfold P
  rw [Nat.cast_pow, Nat.cast_ofNat]
  calc
    (3 : ℤ) ^ (n - 1) ≤ 3 ^ (5 * (30 * w n)) := pow_le_pow_right₀ (by norm_num) hn
    _ = ((3 : ℤ) ^ 5) ^ (30 * w n) := pow_mul _ _ _
    _ ≤ ((2 : ℤ) ^ 8) ^ (30 * w n) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    _ = _ := by rw [← pow_mul, he]

private theorem rows_small {n : ℕ} (hn : 40 ≤ n) : rows n + 2 ≤ n := by
  unfold rows w
  omega

private theorem sum_bound {r : ℕ} {x T : ℤ} (v : ℕ → ℤ)
    (hv : ∀ i < r, |v i| ≤ T) (hx : 0 ≤ x) (hx' : x ≤ T) :
    |(∑ i ∈ range r, v i) - 2 * x| ≤ ((r : ℤ) + 2) * T := by
  have hs : |∑ i ∈ range r, v i| ≤ (r : ℤ) * T := by
    calc
      _ ≤ ∑ i ∈ range r, |v i| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ range r, T := sum_le_sum fun i hi => hv i (mem_range.mp hi)
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]
  obtain ⟨hl, hu⟩ := abs_le.mp hs
  rw [abs_le, add_mul]
  omega

private theorem scale_lt (b t : ℕ) :
    (2 : ℤ) ^ 70000 * 2 ^ (b + t + 128) < 2 ^ (b + 1) * 2 ^ (t + 1000000) := by
  rw [← pow_add, ← pow_add]
  exact pow_lt_pow_right₀ (by norm_num) (by omega)

/-- The residual signed carry fits in the reserved binary places. -/
theorem magnitude {n : ℕ} (hs : Size n) {x c : ℤ} (hx : 0 ≤ x) (hx' : x < (P n : ℤ))
    (v : ℕ → ℤ) (hv : ∀ i < rows n, |Q * v i| ≤ (2 : ℤ) ^ (bits n + period + 128))
    (hc : (∑ i ∈ range (rows n), v i) - 2 * x = 2 ^ (bits n + 1) * c) :
    |c| < (2 : ℤ) ^ extra := by
  have hrows : (rows n : ℤ) + 2 ≤ 2 ^ 70000 := by
    have hn := rows_small ((show 40 ≤ (2 : ℕ) ^ 120 by norm_num).trans hs.1)
    exact_mod_cast hn.trans hs.2
  have hv' : ∀ i < rows n, |v i| ≤ (2 : ℤ) ^ (bits n + period + 128) := by
    intro i hi
    apply le_trans _ (hv i hi)
    rw [abs_mul]
    exact le_mul_of_one_le_left (abs_nonneg _) (by unfold Q; norm_num)
  have hxt : x ≤ (2 : ℤ) ^ (bits n + period + 128) := by
    exact (hx'.le.trans (modulus_bound n)).trans
      (pow_le_pow_right₀ (by norm_num) ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))
  have h := sum_bound v hv' hx hxt
  rw [hc, abs_mul, abs_of_pos (show (0 : ℤ) < 2 ^ (bits n + 1) by positivity)] at h
  apply lt_of_mul_lt_mul_left _ (show (0 : ℤ) ≤ 2 ^ (bits n + 1) by positivity)
  exact lt_of_le_of_lt (h.trans (mul_le_mul_of_nonneg_right hrows (by positivity)))
    (scale_lt (bits n) period)

end Route
