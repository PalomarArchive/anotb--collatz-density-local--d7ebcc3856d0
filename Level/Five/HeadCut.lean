module

public import Level.Five.HeadCutDefs
public import Level.Five.PrefixCrestCutoff
public import Level.Five.MarkedStreamDefs

/-!
# Grouped Fourier coefficients of completed heads

After the conductor cutoff, split each word into a head and a suffix.
The head offset contributes its own phase. The suffix sum depends on the
head only through its length and count, so it can be grouped by count.
-/

@[expose] public section
namespace CollatzLocal.Five
open Finset CollatzPosDens CollatzPosDens.Level.FixedTime

variable {H L L' D a : ℕ} {V : Finset BWord} {J : Finset ℕ} {ξ : ResidueGroup a}

theorem head_phase_append (ξ : ResidueGroup a) (w v : BWord) :
    fxChar a (-(headResidue a (w ++ v) * ξ)) = fxChar a (-(headResidue a w * ξ)) *
      fxChar a (-(headResidue a v * (3 ^ ones w * (ξ * 2⁻¹ ^ w.length)))) := by
  rw [Marked.headResidue_append, ← AddChar.map_add_eq_mul]
  congr 1
  ring

theorem sum_extend_phase (hV : V ⊆ allWords H) (L : ℕ) (ξ : ResidueGroup a) :
    (∑ u ∈ extend V L with a ≤ ones u, ((2 : ℂ) ^ (H + L))⁻¹ *
      fxChar a (-(headResidue a u * ξ))) =
    ∑ w ∈ V, ((2 : ℂ) ^ H)⁻¹ * fxChar a (-(headResidue a w * ξ)) *
      Marked.shiftedStream a (ones w) H L ξ := by
  rw [sum_filter, sum_extend]
  refine sum_congr rfl fun w hw => ?_
  rw [Marked.shiftedStream, sum_filter, mul_sum, mul_sum]
  refine sum_congr rfl fun v _ => ?_
  simp only [ones_append, show a ≤ ones w + ones v ↔ a - ones w ≤ ones v by omega]
  split
  · rw [head_phase_append, mem_allWords.mp (hV hw), pow_add, mul_inv]
    ring
  · rw [mul_zero, mul_zero]

/-- Exact at every count, including a head that already reaches the conductor. -/
theorem groupMass_extend_fxDft (hV : V ⊆ allWords H) (hJ : ∀ w ∈ V, ones w ∈ J)
    (hD : H + L ≤ D) (ha : a ≤ D) (hξ : IsUnit ξ) :
    ((3 : ℂ) ^ D)⁻¹ * fxDft D (fun y => (groupMass D (extend V L) y : ℂ))
        (3 ^ (D - a) * (ξ.val : ResidueGroup D)) =
      ∑ d ∈ J, (((2 : ℂ) ^ H)⁻¹ *
        ∑ w ∈ V with ones w = d, fxChar a (-(headResidue a w * ξ))) *
          Marked.shiftedStream a d H L ξ := by
  refine (groupMass_fxDft (extend_subset hV L) hD ha hξ).trans ((sum_extend_phase hV L ξ).trans ?_)
  rw [← sum_fiberwise_of_maps_to (s := V) (g := ones) (t := J) hJ]
  refine sum_congr rfl fun d _ => ?_
  rw [mul_sum, sum_mul]
  exact sum_congr rfl fun w hw => by rw [(mem_filter.mp hw).2]

/-- Subtract before taking norms. The two lengths have identical head phases. -/
theorem groupMass_extend_sub_fxDft (hV : V ⊆ allWords H) (hJ : ∀ w ∈ V, ones w ∈ J)
    (hD' : H + L' ≤ D) (hD : H + L ≤ D) (ha : a ≤ D) (hξ : IsUnit ξ) :
    ((3 : ℂ) ^ D)⁻¹ * fxDft D (fun y =>
      ((groupMass D (extend V L') y - groupMass D (extend V L) y : ℝ) : ℂ))
        (3 ^ (D - a) * (ξ.val : ResidueGroup D)) =
      ∑ d ∈ J, (((2 : ℂ) ^ H)⁻¹ *
        ∑ w ∈ V with ones w = d, fxChar a (-(headResidue a w * ξ))) *
          (Marked.shiftedStream a d H L' ξ - Marked.shiftedStream a d H L ξ) := by
  simp only [mul_sub, sum_sub_distrib]
  rw [← groupMass_extend_fxDft hV hJ hD' ha hξ, ← groupMass_extend_fxDft hV hJ hD ha hξ]
  simp only [fxDft, Complex.ofReal_sub, sub_mul, sum_sub_distrib, mul_sub]

end CollatzLocal.Five
end
