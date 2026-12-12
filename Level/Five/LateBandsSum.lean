module

public import Level.Five.BandBound
public import Level.Five.LatePricesBounds

/-!
# Summing arbitrarily many late conductor bands

Every full step from `m` to `⌊26 m / 25⌋` grows by a factor of at least
1.039. The remaining squared budget then decreases by at least 14 percent.
The last band may be arbitrarily short. Two independent factors scale the
Fourier and discarded-mass bounds.
-/

@[expose] public section

namespace CollatzLocal.Five.LateBands

open CollatzPosDens LatePrices

variable {m n j k Q : ℕ}

private theorem growth_real (hr : 1039 * m ≤ 1000 * n) :
    1.039 * (m : ℝ) ≤ n := by
  have h : 1039 * (m : ℝ) ≤ 1000 * n := by exact_mod_cast hr
  linarith only [h]

theorem g_step (j : ℕ) (hm : 0 < m) (hr : 1039 * m ≤ 1000 * n) :
    g j n ^ 2 ≤ 0.86 * g j m ^ 2 := by
  have hn : 0 < n := by omega
  have hp := pow_le_pow_left₀ (by positivity) (growth_real hr) 9
  rw [mul_pow] at hp
  have h9 : (m : ℝ) ^ 9 ≤ 0.86 ^ 2 * (n : ℝ) ^ 9 := by
    linarith only [hp, show 0 ≤ (m : ℝ) ^ 9 by positivity]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, ← pow_mul, ← pow_mul, show 2 * 2 = 4 by rfl, g_fourth, g_fourth,
    ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  have hl := LatePrices.log_nonneg j
  linarith only [mul_le_mul_of_nonneg_left h9
    (by positivity : 0 ≤ 384000 ^ 4 * Real.log (lateLength j) ^ 3)]

theorem h_step (hm : 0 < m) (hr : 1039 * m ≤ 1000 * n) :
    6 / (m : ℝ) ^ 2 + h n ≤ h m := by
  have hp := pow_le_pow_left₀ (by positivity) (growth_real hr) 2
  unfold h
  refine (add_le_add le_rfl (div_le_div_of_nonneg_left (by norm_num)
    (by positivity) hp)).trans ?_
  rw [mul_pow, ← div_div, ← add_div]
  exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)

private theorem step_prices (A : ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hm : 0 < m) (hr : 1039 * m ≤ 1000 * n) :
    0.14 * (A * g j m) ^ 2 + (A * g j n) ^ 2 ≤ (A * g j m) ^ 2 ∧
    C * (6 / (m : ℝ) ^ 2) + C * h n ≤ C * h m := by
  constructor
  · rw [mul_pow, mul_pow]
    linarith only [mul_le_mul_of_nonneg_left (g_step j hm hr) (sq_nonneg A)]
  · rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (h_step hm hr) hC

/-- A uniform estimate over every finite interval above the lower gate.
The multipliers `A` and `C` apply to the norm and to the absolute error respectively. -/
theorem combine {D : ℕ} {f : ResidueGroup D → ℝ} {A C : ℝ}
    (hk : 2 ^ 20 ≤ k) (hkQ : k ≤ Q) (hC : 0 ≤ C)
    (step : ∀ m n, k ≤ m → m < n → n ≤ Q → 25 * n ≤ 26 * m →
      BandBound m n f (0.14 * (A * g j m) ^ 2) (C * (6 / (m : ℝ) ^ 2))) :
    BandBound k Q f ((A * g j k) ^ 2) (C * h k) := by
  suffices aux : ∀ l m : ℕ, k ≤ m → m ≤ Q → Q - m = l →
      BandBound m Q f ((A * g j m) ^ 2) (C * h m) from aux _ k le_rfl hkQ rfl
  intro l
  induction l using Nat.strong_induction_on with
  | h l ih =>
    intro m hkm hmQ hl
    rcases hmQ.eq_or_lt with rfl | hmQ
    · exact (BandBound.empty _ f).mono (sq_nonneg _) (mul_nonneg hC (h_nonneg _))
    by_cases hlast : 25 * Q ≤ 26 * m
    · refine (step m Q hkm hmQ le_rfl hlast).mono ?_ ?_
      · exact mul_le_of_le_one_left (sq_nonneg _) (by norm_num)
      · exact mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)) hC
    let n := 26 * m / 25
    have hmn : m < n := by unfold n; omega
    have hnQ : n ≤ Q := by unfold n; omega
    have hr : 1039 * m ≤ 1000 * n := by unfold n; omega
    have head := step m n hkm hmn hnQ (by unfold n; omega)
    have tail := ih (Q - n) (by omega) n (hkm.trans hmn.le) hnQ rfl
    obtain ⟨he, ht⟩ := step_prices (j := j) A hC (by omega : 0 < m) hr
    exact (head.join hmn.le hnQ tail).mono he ht

end CollatzLocal.Five.LateBands
end
