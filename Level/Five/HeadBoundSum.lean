module

public import Level.Five.HeadLift

/-!
# Energy of Fourier sums indexed by the head count

Each primitive coefficient is a sum of head coefficients times
continuations. Cauchy–Schwarz uses their total squared magnitudes
before Parseval sums the exact head energies.
-/

@[expose] public section

namespace CollatzLocal.Five

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime

theorem head_products_sq {ι : Type*} (J : Finset ι) (p q : ι → ℂ) :
    ‖∑ i ∈ J, p i * q i‖ ^ 2 ≤ (∑ i ∈ J, ‖q i‖ ^ 2) * ∑ i ∈ J, ‖p i‖ ^ 2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simp only [norm_mul]
  rw [mul_comm (∑ i ∈ J, ‖q i‖ ^ 2)]
  exact sum_mul_sq_le_sq_mul_sq J (fun i => ‖p i‖) (fun i => ‖q i‖)

variable {D m n : ℕ}

/-- Any continuation with a common bound on the sum of its squared magnitudes.
The choice of continuation may depend on the conductor and the primitive unit. -/
theorem head_sum_energy (hmn : m ≤ n) (hn : n ≤ D) (f : ResidueGroup D → ℝ)
    (H : ℕ) (V : Finset BWord) (J : Finset ℕ) {K : ℝ} (hK : 0 ≤ K)
    (hF : ∀ a, m < a → a ≤ n → ∀ ξ : ResidueGroup a, IsUnit ξ → ∃ t : ℕ → ℂ,
      ((3 : ℂ) ^ D)⁻¹ * fxDft D (fun y => (f y : ℂ))
        (3 ^ (D - a) * (ξ.val : ResidueGroup D)) =
        (∑ d ∈ J, (((2 : ℂ) ^ H)⁻¹ *
          ∑ w ∈ V with ones w = d, fxChar a (-(headResidue a w * ξ))) * t d) ∧
      (∑ d ∈ J, ‖t d‖ ^ 2) ≤ K) :
    residueAvg D (fun y => detail m n f y ^ 2) ≤
      K * ∑ d ∈ J, residueAvg n (fun y => headDensity n H V d y ^ 2) := by
  apply head_detail_energy hmn hn f H V J hK
  intro a hma han ξ hξ
  obtain ⟨t, he, ht⟩ := hF a hma han ξ hξ
  rw [he]
  exact (head_products_sq J (fun d => ((2 : ℂ) ^ H)⁻¹ *
    ∑ w ∈ V with ones w = d, fxChar a (-(headResidue a w * ξ))) t).trans
    (mul_le_mul_of_nonneg_right ht (sum_nonneg fun _ _ => sq_nonneg _))

/-- The first possible conductor gives the largest fifth-power bound. -/
theorem head_decay_sum {a : ℕ} (hma : m < a) {J : Finset ℕ}
    (hdepth : ∀ d ∈ J, d + 1158 ≤ m + 1) {t : ℕ → ℂ}
    (ht : ∀ d ∈ J, ‖t d‖ ^ 2 ≤ (0.00001 : ℝ) ^ 2 * (1000 / ((a - d : ℕ) : ℝ)) ^ 5) :
    (∑ d ∈ J, ‖t d‖ ^ 2) ≤
      (0.00001 : ℝ) ^ 2 * ∑ d ∈ J, (1000 / ((m + 1 - d : ℕ) : ℝ)) ^ 5 := by
  rw [mul_sum]
  refine sum_le_sum fun d hd => (ht d hd).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  have := hdepth d hd
  apply pow_le_pow_left₀ (by positivity)
  exact div_le_div_of_nonneg_left (by norm_num) (Nat.cast_pos.mpr (by omega))
    (Nat.cast_le.mpr (by omega))

/-- A factored coefficient with the marked fifth-power estimate on each count. -/
theorem head_power_energy (hmn : m ≤ n) (hn : n ≤ D) (f : ResidueGroup D → ℝ)
    (H : ℕ) (V : Finset BWord) (J : Finset ℕ) (hdepth : ∀ d ∈ J, d + 1158 ≤ m + 1)
    (hF : ∀ a, m < a → a ≤ n → ∀ ξ : ResidueGroup a, IsUnit ξ → ∃ t : ℕ → ℂ,
      ((3 : ℂ) ^ D)⁻¹ * fxDft D (fun y => (f y : ℂ))
        (3 ^ (D - a) * (ξ.val : ResidueGroup D)) =
        (∑ d ∈ J, (((2 : ℂ) ^ H)⁻¹ *
          ∑ w ∈ V with ones w = d, fxChar a (-(headResidue a w * ξ))) * t d) ∧
      ∀ d ∈ J, ‖t d‖ ^ 2 ≤ (0.00001 : ℝ) ^ 2 * (1000 / ((a - d : ℕ) : ℝ)) ^ 5) :
    residueAvg D (fun y => detail m n f y ^ 2) ≤
      ((0.00001 : ℝ) ^ 2 * ∑ d ∈ J, (1000 / ((m + 1 - d : ℕ) : ℝ)) ^ 5) *
        ∑ d ∈ J, residueAvg n (fun y => headDensity n H V d y ^ 2) := by
  refine head_sum_energy hmn hn f H V J
    (mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => by positivity)) ?_
  intro a hma han ξ hξ
  obtain ⟨t, he, ht⟩ := hF a hma han ξ hξ
  exact ⟨t, he, head_decay_sum hma hdepth ht⟩

end CollatzLocal.Five
end
