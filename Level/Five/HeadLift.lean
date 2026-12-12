module

public import Level.Five.HeadLiftDft
public import Level.Five.HeadLiftFrequency
public import Level.Five.FiltersDft

/-!
# Transfer from primitive frequencies to a full detail

On the ambient group, every frequency in the detail window comes from
a unit at its conductor. Use the assumed bound there and zero elsewhere.
Summing the nonnegative majorant over the entire ambient group recovers
the head energies by normalized Parseval and invariance of lifted means.
-/

@[expose] public section

namespace CollatzLocal.Five

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime

variable {D m n a : ℕ}

theorem headDensity_fxDft_div (ha : a ≤ n) (hn : n ≤ D) (H : ℕ) (V : Finset BWord)
    (d : ℕ) (ξ : ResidueGroup a) :
    ((3 : ℂ) ^ D)⁻¹ * fxDft D (fun y => (headDensity n H V d (residueReduction hn y) : ℂ))
        (3 ^ (D - a) * (ξ.val : ResidueGroup D)) =
      (∑ w ∈ V with ones w = d, fxChar a (-(headResidue a w * ξ))) / (2 : ℂ) ^ H := by
  rw [headDensity_fxDft_lift ha hn H V d ξ, inv_mul_eq_div]

/-- Sum the primitive bounds on a whole band, with no count or conductor loss. -/
theorem head_detail_energy (hmn : m ≤ n) (hn : n ≤ D) (f : ResidueGroup D → ℝ)
    (H : ℕ) (V : Finset BWord) (J : Finset ℕ) {K : ℝ} (hK : 0 ≤ K)
    (hF : ∀ a, m < a → a ≤ n → ∀ ξ : ResidueGroup a, IsUnit ξ →
      ‖((3 : ℂ) ^ D)⁻¹ * fxDft D (fun y => (f y : ℂ))
        (3 ^ (D - a) * (ξ.val : ResidueGroup D))‖ ^ 2 ≤
      K * ∑ d ∈ J, ‖((2 : ℂ) ^ H)⁻¹ *
        ∑ w ∈ V with ones w = d, fxChar a (-(headResidue a w * ξ))‖ ^ 2) :
    residueAvg D (fun y => detail m n f y ^ 2) ≤
      K * ∑ d ∈ J, residueAvg n (fun y => headDensity n H V d y ^ 2) := by
  let g (d : ℕ) (y : ResidueGroup D) := headDensity n H V d (residueReduction hn y)
  have point (ω : ResidueGroup D) :
      ‖((3 : ℂ) ^ D)⁻¹ * fxDft D (fun y => (detail m n f y : ℂ)) ω‖ ^ 2 ≤
        K * ∑ d ∈ J, ‖((3 : ℂ) ^ D)⁻¹ * fxDft D (fun y => (g d y : ℂ)) ω‖ ^ 2 := by
    rw [fxDft_detail hmn hn f ω]
    split
    · next h =>
      obtain ⟨a, hma, han, ξ, hξ, he⟩ := detail_frequency hmn hn h.1 h.2
      rw [he]
      simpa only [g, headDensity_fxDft_lift han hn H V] using hF a hma han ξ hξ
    · rw [mul_zero, norm_zero, zero_pow two_ne_zero]
      exact mul_nonneg hK (sum_nonneg fun _ _ => sq_nonneg _)
  rw [← normalized_fxDft_energy]
  refine (sum_le_sum fun ω _ => point ω).trans_eq ?_
  rw [← mul_sum, sum_comm]
  refine congrArg (K * ·) (sum_congr rfl fun d _ => ?_)
  rw [normalized_fxDft_energy]
  exact residueAvg_comp_residueReduction hn (fun y => headDensity n H V d y ^ 2)

end CollatzLocal.Five
end
