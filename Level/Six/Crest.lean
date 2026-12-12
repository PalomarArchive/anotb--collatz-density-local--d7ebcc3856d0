module

public import Level.Dyadic.Peak

/-!
# The continuation bound in the last-bit estimate

A suffix starting after j odd steps sees the conductor reduced by j.
At a putative first violation, the comparison can also use the trivial
bound at conductor 2048. We work with squares to keep every exponent
in the induction integral.
-/

@[expose] public section

namespace CollatzLocal.Binary
open Finset CollatzPosDens CollatzPosDens.Level.FixedTime

structure Crest (s : ℕ) (M : ℝ) : Prop where
  big : 2048 < s
  pos : 0 < M
  above : (2048 : ℝ) ^ 5 < (s : ℝ) ^ 5 * M ^ 2
  lower : ∀ r : ℕ, 0 < r → r ≤ s → ∀ y : ResidueGroup r, IsUnit y →
    (r : ℝ) ^ 5 * ‖refLawDft r y‖ ^ 2 ≤ (s : ℝ) ^ 5 * M ^ 2

noncomputable def factor (n : ℕ) : ℝ :=
  Real.sqrt ((min 6 (1 + (n : ℝ) / 2048)) ^ 5)

theorem factor_sq (n : ℕ) : factor n ^ 2 = (min 6 (1 + (n : ℝ) / 2048)) ^ 5 :=
  Real.sq_sqrt (by positivity)

theorem factor_nn (n : ℕ) : 0 ≤ factor n := Real.sqrt_nonneg _

namespace Crest

variable {s j n : ℕ} {M : ℝ}

theorem charge (hp : Crest s M) : 1 ≤ ((s : ℝ) / 2048) ^ 3 * M := by
  have hs : 2048 < (s : ℝ) := by exact_mod_cast hp.big
  have hs₁ : 1 ≤ (s : ℝ) / 2048 := by linarith only [hs]
  have h : 1 ≤ ((s : ℝ) / 2048) ^ 5 * M ^ 2 := by
    rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity), one_mul]
    exact hp.above.le
  have hM := hp.pos
  refine (sq_le_sq₀ (by norm_num) (by positivity)).mp ?_
  rw [one_pow, mul_pow, ← pow_mul]
  exact h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hs₁ (by decide)) (sq_nonneg _))

private theorem cap (hp : Crest s M) (hj : j ≤ n) (ht : 6 * j ≤ 5 * s)
    {A : ℝ} (hA : 0 ≤ A) (ha : A ≤ 1)
    (hl : ((s - j : ℕ) : ℝ) ^ 5 * A ^ 2 ≤ (s : ℝ) ^ 5 * M ^ 2) :
    A ≤ factor n * M := by
  let D := max (2048 : ℝ) ((s - j : ℕ) : ℝ)
  have hd : 2048 ≤ D := le_max_left _ _
  have hd' : ((s - j : ℕ) : ℝ) ≤ D := le_max_right _ _
  have hd₀ : 0 < D := by linarith only [hd]
  have he : D ^ 5 * A ^ 2 ≤ (s : ℝ) ^ 5 * M ^ 2 := by
    rcases max_choice (2048 : ℝ) ((s - j : ℕ) : ℝ) with h|h
    · rw [show D = _ from h]
      refine le_trans ?_ hp.above.le
      exact mul_le_of_le_one_right (by norm_num) (pow_le_one₀ hA ha)
    · rwa [show D = _ from h]
  have hh : (s : ℝ) ≤ min 6 (1 + (n : ℝ) / 2048) * D := by
    have hle : j ≤ s := by omega
    rw [Nat.cast_sub hle] at hd'
    have ht' : (6 : ℝ) * j ≤ 5 * s := by exact_mod_cast ht
    have hj' : (j : ℝ) ≤ n := by exact_mod_cast hj
    rw [← div_le_iff₀ hd₀, le_min_iff, div_le_iff₀ hd₀, div_le_iff₀ hd₀]
    have hh' := mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α := ℝ) n)
    exact ⟨by linarith only [ht', hd'], by linarith only [hj', hd', hh']⟩
  have hf := factor_nn n
  have hM := hp.pos
  refine (sq_le_sq₀ hA (by positivity)).mp ?_
  apply le_of_mul_le_mul_left _ (pow_pos hd₀ 5)
  refine (he.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hh 5)
    (sq_nonneg _))).trans_eq ?_
  rw [mul_pow _ _ 2, factor_sq, mul_pow]
  ring

/-- A retained count consumes at most five sixths of the conductor. -/
theorem continuation (hp : Crest s M) (hj : j ≤ n) (ht : 6 * j ≤ 5 * s)
    {a : ResidueGroup s} (ha : IsUnit a) :
    ‖refLawDft s (3 ^ j * a)‖ ≤ factor n * M := by
  apply hp.cap hj ht (norm_nonneg _) (norm_refLawDft_le_one _ _)
  have hs := hp.big
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' (show j ≤ s by omega)
  rw [Nat.add_sub_cancel, refLawDft_three_pow_mul]
  exact hp.lower r (by omega) (by omega) _ (ha.map _)

end Crest
end CollatzLocal.Binary
end
