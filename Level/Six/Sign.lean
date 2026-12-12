module

public import Level.Dyadic.Bin
public import Level.Dyadic.Group

/-!
# Cancellation at the last bit

The sign of a numerator depends only on the last bit. At fixed total
count the signed sum is a first difference of a binomial row. Its
absolute values telescope on the two sides of the central coefficient.
-/

@[expose] public section
namespace CollatzLocal.Binary
open Finset CollatzPosDens.Level.FixedTime

noncomputable def lastWeight (m : ℕ) : ℝ :=
  ∑ j ∈ range (m + 1), ‖∑ w ∈ part m j, (-1 : ℂ) ^ num w‖

private theorem sign_snoc (w : BWord) (b : Bool) :
    (-1 : ℂ) ^ num (w ++ [b]) = if b then -1 else 1 := by
  induction w with
  | nil => cases b <;> norm_num [num]
  | cons a w ih =>
    cases a with
    | false => exact ih
    | true =>
      have he : (-1 : ℂ) ^ (2 ^ (w ++ [b]).length) = 1 := by
        rw [List.length_append, List.length_singleton, pow_succ', pow_mul]
        norm_num
      rw [List.cons_append, num, pow_add, he, one_mul, pow_mul,
        show (-1 : ℂ) ^ 3 = -1 by norm_num, ih]

private theorem allWords_snoc (n : ℕ) :
    allWords (n + 1) =
      ((univ : Finset Bool) ×ˢ allWords n).image (fun p => p.2 ++ [p.1]) := by
  ext v
  simp only [mem_allWords, mem_image, mem_product, mem_univ, true_and]
  constructor
  · intro hv
    rcases List.eq_nil_or_concat' v with rfl | ⟨w, b, rfl⟩
    · simp at hv
    · exact ⟨(b, w), by simpa using hv, rfl⟩
  · rintro ⟨⟨b, w⟩, hw, rfl⟩
    change w.length = n at hw
    simp [hw]

/-- Last bits zero and one contribute the neighboring binomial coefficients
with opposite signs. -/
theorem last_sign_sum (n j : ℕ) :
    ∑ w ∈ part (n + 1) j, (-1 : ℂ) ^ num w =
      (n.choose j : ℂ) - (if j = 0 then 0 else (n.choose (j - 1) : ℂ)) := by
  have hinj : Function.Injective (fun p : Bool × BWord => p.2 ++ [p.1]) := by
    rintro ⟨b, w⟩ ⟨c, v⟩ he
    have hr : b = c ∧ w = v := by simpa using congrArg List.reverse he
    exact Prod.ext hr.1 hr.2
  rw [part, sum_filter, allWords_snoc, sum_image (fun p _ q _ he => hinj he),
    sum_product, Fintype.sum_bool]
  have ht (w : BWord) : ones (w ++ [true]) = ones w + 1 := by simp [ones]
  have hf (w : BWord) : ones (w ++ [false]) = ones w := by simp [ones]
  simp only [ht, hf, sign_snoc, Bool.false_eq_true, ↓reduceIte]
  cases j with
  | zero =>
    simp only [Nat.add_one, Nat.succ_ne_zero, ↓reduceIte, sum_const_zero, zero_add, sub_zero]
    rw [← sum_filter, sum_const, nsmul_eq_mul, bin_card, mul_one]
  | succ j =>
    simp only [Nat.add_one, Nat.succ.injEq, Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one]
    rw [← sum_filter, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul,
      bin_card, bin_card]
    ring

private theorem sign_partial (n k : ℕ) :
    ∑ j ∈ range (k + 1), ‖∑ w ∈ part (n + 1) j, (-1 : ℂ) ^ num w‖ =
      if k ≤ n / 2 then (n.choose k : ℝ)
      else 2 * (n.choose (n / 2) : ℝ) - (n.choose k : ℝ) := by
  induction k with
  | zero => simp [last_sign_sum]
  | succ k ih =>
    have he : ‖(n.choose (k + 1) : ℂ) - (n.choose k : ℂ)‖ =
        |(n.choose (k + 1) : ℝ) - (n.choose k : ℝ)| := by
      rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub,
        Complex.ofReal_natCast, Complex.ofReal_natCast]
    rw [sum_range_succ, ih, last_sign_sum, ite_eq_right (Nat.succ_ne_zero k),
      Nat.succ_sub_one, he]
    by_cases hl : k < n / 2
    · have hm : (n.choose k : ℝ) ≤ n.choose (k + 1) := by
        exact_mod_cast Nat.choose_le_succ_of_lt_half_left hl
      rw [ite_eq_left hl.le, ite_eq_left (show k + 1 ≤ n / 2 from hl),
        abs_of_nonneg (sub_nonneg.mpr hm)]
      ring
    · have hm : (n.choose (k + 1) : ℝ) ≤ n.choose k := by
        apply Nat.cast_le.mpr
        apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos k)
        rw [Nat.choose_succ_right_eq]
        exact Nat.mul_le_mul_left _ (by omega)
      rw [ite_eq_right (show ¬ k + 1 ≤ n / 2 from hl), abs_of_nonpos (sub_nonpos.mpr hm)]
      by_cases hc : k ≤ n / 2
      · rw [ite_eq_left hc, show k = n / 2 by omega]
        ring
      · rw [ite_eq_right hc]
        ring

/-- The absolute sum is twice the central coefficient of the previous row. -/
theorem lastWeight_eq (n : ℕ) : lastWeight (n + 1) = 2 * (n.choose (n / 2) : ℝ) := by
  rw [lastWeight, sign_partial, ite_eq_right (by omega), Nat.choose_succ_self,
    Nat.cast_zero, sub_zero]

private theorem sign_next (n : ℕ) :
    (2 * (n + 1)).choose (n + 1) = 2 * (2 * n + 1).choose n := by
  rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, Nat.choose_succ_succ',
    Nat.choose_symm_half, two_mul ((2 * n + 1).choose n)]

/-- A Wallis bound with equality in the rows of lengths two and four. -/
private theorem sign_even (n : ℕ) :
    (28 * n + 8) * ((2 * n).choose n) ^ 2 ≤ 9 * (2 ^ (2 * n)) ^ 2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    by_cases hn : n = 0
    · subst n
      decide
    have h : (n + 1) * (2 * (n + 1)).choose (n + 1) =
        2 * (2 * n + 1) * (2 * n).choose n := by
      rw [sign_next, ← Nat.choose_symm_half, mul_left_comm, Nat.mul_comm (n + 1),
        ← Nat.add_one_mul_choose_eq]
      exact (Nat.mul_assoc _ _ _).symm
    have hc : (28 * (n + 1) + 8) * (2 * (2 * n + 1)) ^ 2 ≤
        (16 * (n + 1) ^ 2) * (28 * n + 8) := by
      nlinarith only [show 1 ≤ n by omega]
    apply Nat.le_of_mul_le_mul_left _ (show 0 < (n + 1) ^ 2 by positivity)
    calc
      _ = (28 * (n + 1) + 8) * (2 * (2 * n + 1) * (2 * n).choose n) ^ 2 := by
        rw [← h]
        ring
      _ = (28 * (n + 1) + 8) * (2 * (2 * n + 1)) ^ 2 * ((2 * n).choose n) ^ 2 := by ring
      _ ≤ (16 * (n + 1) ^ 2) * (28 * n + 8) * ((2 * n).choose n) ^ 2 :=
        Nat.mul_le_mul_right _ hc
      _ = (16 * (n + 1) ^ 2) * ((28 * n + 8) * ((2 * n).choose n) ^ 2) := Nat.mul_assoc ..
      _ ≤ (16 * (n + 1) ^ 2) * (9 * (2 ^ (2 * n)) ^ 2) := Nat.mul_le_mul_left _ ih
      _ = _ := by
        rw [show 2 * (n + 1) = 2 * n + 2 by omega, pow_add]
        ring

private theorem sign_center (u : ℕ) :
    (14 * u + 8) * (u.choose (u / 2)) ^ 2 ≤ 9 * (2 ^ u) ^ 2 := by
  obtain ⟨n, hn | hn⟩ : ∃ n, u = 2 * n ∨ u = 2 * n + 1 := ⟨u / 2, by omega⟩
  · rw [hn, show 2 * n / 2 = n by omega, show 14 * (2 * n) = 28 * n by ring]
    exact sign_even n
  · rw [hn, show (2 * n + 1) / 2 = n by omega]
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 4 by decide)
    have h := sign_even (n + 1)
    rw [sign_next] at h
    calc
      _ = (14 * (2 * n + 1) + 8) * (2 * (2 * n + 1).choose n) ^ 2 := by ring
      _ ≤ (28 * (n + 1) + 8) * (2 * (2 * n + 1).choose n) ^ 2 :=
        Nat.mul_le_mul_right _ (by omega)
      _ ≤ 9 * (2 ^ (2 * (n + 1))) ^ 2 := h
      _ = _ := by
        rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, pow_succ 2 (2 * n + 1)]
        ring

theorem lastWeight_sq {m : ℕ} (hm : 1 ≤ m) :
    (14 * (m : ℝ) - 6) * lastWeight m ^ 2 ≤ 9 * ((2 : ℝ) ^ m) ^ 2 := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have h : (14 * (n : ℝ) + 8) * (n.choose (n / 2) : ℝ) ^ 2 ≤ 9 * ((2 : ℝ) ^ n) ^ 2 := by
    exact_mod_cast sign_center n
  rw [lastWeight_eq, pow_succ (2 : ℝ) n, Nat.cast_add, Nat.cast_one]
  linarith only [h]

theorem lastWeight_le_const {m : ℕ} (hm : 1 ≤ m) {c : ℝ} (hc : 0 ≤ c)
    (hb : 9 * m ≤ c ^ 2 * (14 * m - 6 : ℝ)) :
    lastWeight m ≤ c * (2 : ℝ) ^ m / Real.sqrt m := by
  apply (le_div_iff₀ (by positivity : 0 < Real.sqrt (m : ℝ))).mpr
  apply le_of_pow_le_pow_left₀ (show (2 : ℕ) ≠ 0 by decide) (by positivity)
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m), mul_pow]
  linarith only [mul_le_mul_of_nonneg_right hb (sq_nonneg (lastWeight m)),
    mul_le_mul_of_nonneg_left (lastWeight_sq hm) (sq_nonneg c)]

theorem lastWeight_le {m : ℕ} (hm : 1 ≤ m) :
    lastWeight m ≤ (2 : ℝ) ^ m / Real.sqrt m := by
  by_cases h : m = 1
  · subst m
    rw [lastWeight_eq 0]
    norm_num
  have h2 : (2 : ℝ) ≤ m := by exact_mod_cast (show 2 ≤ m by omega)
  simpa only [one_mul] using lastWeight_le_const hm (show (0 : ℝ) ≤ 1 by norm_num)
    (by linarith only [h2])

theorem lastWeight_le_81 {m : ℕ} (hm : 64 ≤ m) :
    lastWeight m ≤ 0.81 * (2 : ℝ) ^ m / Real.sqrt m := by
  have h : (64 : ℝ) ≤ m := by exact_mod_cast hm
  exact lastWeight_le_const (by omega) (by norm_num) (by linarith only [h])

end CollatzLocal.Binary
end
