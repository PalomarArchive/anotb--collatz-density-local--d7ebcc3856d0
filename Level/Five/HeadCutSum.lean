module

public import Level.Five.HeadCut

/-!
# Finite sums over terminal lengths

With a common head family, the total coefficient is a sum over head
counts against a single linear combination of the suffix streams.
Repeated terminal lengths and signed weights are allowed.
-/

@[expose] public section
namespace CollatzLocal.Five
open Finset CollatzPosDens CollatzPosDens.Level.FixedTime

variable {ι : Type*} {H D a : ℕ} {V : Finset BWord} {J : Finset ℕ} {ξ : ResidueGroup a}

theorem normalized_fxDft_sum (I : Finset ι) (c : ι → ℝ) (F : ι → ResidueGroup D → ℝ)
    (ω : ResidueGroup D) :
    ((3 : ℂ) ^ D)⁻¹ * fxDft D (fun y => ((∑ i ∈ I, c i * F i y : ℝ) : ℂ)) ω =
      ∑ i ∈ I, (c i : ℂ) * (((3 : ℂ) ^ D)⁻¹ * fxDft D (fun y => (F i y : ℂ)) ω) := by
  simp only [fxDft, Complex.ofReal_sum, Complex.ofReal_mul, sum_mul]
  rw [sum_comm]
  simp only [mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem groupMass_extend_sum_fxDft (hV : V ⊆ allWords H) (hJ : ∀ w ∈ V, ones w ∈ J)
    (I : Finset ι) (c : ι → ℝ) (L : ι → ℕ) (hD : ∀ i ∈ I, H + L i ≤ D)
    (ha : a ≤ D) (hξ : IsUnit ξ) :
    ((3 : ℂ) ^ D)⁻¹ * fxDft D
        (fun y => ((∑ i ∈ I, c i * groupMass D (extend V (L i)) y : ℝ) : ℂ))
        (3 ^ (D - a) * (ξ.val : ResidueGroup D)) =
      ∑ d ∈ J, (((2 : ℂ) ^ H)⁻¹ *
        ∑ w ∈ V with ones w = d, fxChar a (-(headResidue a w * ξ))) *
          ∑ i ∈ I, (c i : ℂ) * Marked.shiftedStream a d H (L i) ξ := by
  rw [normalized_fxDft_sum I c (fun i => groupMass D (extend V (L i)))]
  simp only [mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [groupMass_extend_fxDft hV hJ (hD i hi) ha hξ]
  simp only [mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm ..

end CollatzLocal.Five
end
