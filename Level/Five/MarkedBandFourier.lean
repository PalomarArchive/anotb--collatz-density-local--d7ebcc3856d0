module

public import Level.Five.MarkedBandDefs
public import Level.Five.HeadCutSum

/-!
# Fourier factorization of a full count marker

The phase on a word splits at a fixed head length. At each head count
the marker stays inside the suffix sum, including the bits beyond the
last one needed by the character.
-/

@[expose] public section
namespace CollatzLocal.Five.MarkedBand

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime

noncomputable def weighted (D : ℕ) (V : Finset BWord) (F : ℕ → ℝ)
    (y : ResidueGroup D) : ℝ :=
  ∑ w ∈ V, F (ones w) * bT D 0 w (fun _ => 1) y

theorem all_eq (D B : ℕ) (F : ℕ → ℝ) :
    markedBits D B F = weighted D (allWords B) F := by
  funext y
  exact sum_congr rfl fun _ _ => mul_comm _ _

noncomputable def suffix (a d H L : ℕ) (ξ : ResidueGroup a) (F : ℕ → ℝ) : ℂ :=
  ((2 : ℂ) ^ L)⁻¹ * ∑ v ∈ allWords L with a - d ≤ ones v,
    fxChar a (-(headResidue a v * (3 ^ d * (ξ * 2⁻¹ ^ H)))) * (F (d + ones v) : ℂ)

variable {H L D a : ℕ} {V : Finset BWord} {J : Finset ℕ} {ξ : ResidueGroup a}

theorem weighted_fxDft (hV : V ⊆ allWords H) (hD : H ≤ D) (ha : a ≤ D)
    (hξ : IsUnit ξ) (F : ℕ → ℝ) :
    ((3 : ℂ) ^ D)⁻¹ * fxDft D (fun y => (weighted D V F y : ℂ))
        (3 ^ (D - a) * (ξ.val : ResidueGroup D)) =
      ∑ w ∈ V with a ≤ ones w, ((2 : ℂ) ^ H)⁻¹ *
        fxChar a (-(headResidue a w * ξ)) * (F (ones w) : ℂ) := by
  unfold weighted
  rw [normalized_fxDft_sum V (fun w => F (ones w)) (fun w => bT D 0 w (fun _ => 1)),
    sum_filter]
  simp only [fxDft, fxChar_lift ha]
  refine sum_congr rfl fun w hw => ?_
  have hl := mem_allWords.mp (hV hw)
  rw [bT_fourier ha hξ (((ones_le_length w).trans_eq hl).trans hD), hl]
  split
  · exact mul_comm _ _
  · rw [mul_zero]

theorem extend_phase (hV : V ⊆ allWords H) (L : ℕ) (ξ : ResidueGroup a) (F : ℕ → ℝ) :
    (∑ u ∈ extend V L with a ≤ ones u, ((2 : ℂ) ^ (H + L))⁻¹ *
      fxChar a (-(headResidue a u * ξ)) * (F (ones u) : ℂ)) =
    ∑ w ∈ V, ((2 : ℂ) ^ H)⁻¹ * fxChar a (-(headResidue a w * ξ)) *
      suffix a (ones w) H L ξ F := by
  rw [sum_filter, sum_extend]
  refine sum_congr rfl fun w hw => ?_
  rw [suffix, sum_filter, mul_sum, mul_sum]
  refine sum_congr rfl fun v _ => ?_
  simp only [ones_append, show a ≤ ones w + ones v ↔ a - ones w ≤ ones v by omega]
  split
  · rw [head_phase_append, mem_allWords.mp (hV hw), pow_add, mul_inv]
    ring
  · rw [mul_zero, mul_zero]

theorem extend_fxDft (hV : V ⊆ allWords H) (hJ : ∀ w ∈ V, ones w ∈ J)
    (hD : H + L ≤ D) (ha : a ≤ D) (hξ : IsUnit ξ) (F : ℕ → ℝ) :
    ((3 : ℂ) ^ D)⁻¹ * fxDft D (fun y => (weighted D (extend V L) F y : ℂ))
        (3 ^ (D - a) * (ξ.val : ResidueGroup D)) =
      ∑ d ∈ J, (((2 : ℂ) ^ H)⁻¹ *
        ∑ w ∈ V with ones w = d, fxChar a (-(headResidue a w * ξ))) *
          suffix a d H L ξ F := by
  rw [weighted_fxDft (extend_subset hV L) hD ha hξ, extend_phase hV L ξ F,
    ← sum_fiberwise_of_maps_to (s := V) (g := ones) (t := J) hJ]
  refine sum_congr rfl fun d _ => ?_
  rw [mul_sum, sum_mul]
  exact sum_congr rfl fun w hw => by rw [(mem_filter.mp hw).2]

end CollatzLocal.Five.MarkedBand
end
