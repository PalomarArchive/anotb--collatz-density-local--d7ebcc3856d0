module

public import Level.Five.HeadCutSum

/-!
# A count-dependent terminal family

The admissible suffix family may vary with the observed head count.
This covers a fixed final count with an extra condition on the last bit.
The extension lengths may also vary across the terms of a finite sum.
-/

@[expose] public section
namespace CollatzLocal.Five
open Finset CollatzPosDens CollatzPosDens.Level.FixedTime

variable {H L D a : ℕ} {U V : Finset BWord} {J : Finset ℕ} {ξ : ResidueGroup a}

/-- Fair coefficient of a prescribed family of tails. -/
noncomputable def Marked.shiftedFamily (a d H L : ℕ) (R : Finset BWord) (ξ : ResidueGroup a) : ℂ :=
  ((2 : ℂ) ^ L)⁻¹ * ∑ v ∈ R with a - d ≤ ones v,
    fxChar a (-(headResidue a v * (3 ^ d * (ξ * 2⁻¹ ^ H))))

theorem Marked.shiftedFamily_all (a d H L : ℕ) (ξ : ResidueGroup a) :
    Marked.shiftedFamily a d H L (allWords L) ξ = Marked.shiftedStream a d H L ξ := rfl

theorem sum_head_families {α : Type*} [AddCommMonoid α] {R : ℕ → Finset BWord}
    (hU : U ⊆ extend V L) (hR : ∀ w ∈ V, R (ones w) ⊆ allWords L)
    (hmem : ∀ w ∈ V, ∀ v ∈ allWords L, w ++ v ∈ U ↔ v ∈ R (ones w)) (f : BWord → α) :
    ∑ u ∈ U, f u = ∑ w ∈ V, ∑ v ∈ R (ones w), f (w ++ v) := by
  have he : (extend V L).filter (fun u => u ∈ U) = U := by
    ext u
    rw [mem_filter]
    exact ⟨And.right, fun hu => ⟨hU hu, hu⟩⟩
  calc
    _ = ∑ u ∈ extend V L with u ∈ U, f u := by rw [he]
    _ = _ := by
      rw [sum_filter, sum_extend]
      refine sum_congr rfl fun w hw => ?_
      rw [← sum_filter]
      refine sum_congr ?_ fun _ _ => rfl
      ext v
      rw [mem_filter]
      exact ⟨fun hv => (hmem w hw v hv.1).mp hv.2,
        fun hv => ⟨hR w hw hv, (hmem w hw v (hR w hw hv)).mpr hv⟩⟩

private theorem suffix_family_phase (R : Finset BWord) (L : ℕ) (ξ : ResidueGroup a)
    {w : BWord} (hw : w.length = H) :
    (∑ v ∈ R, if a ≤ ones (w ++ v) then ((2 : ℂ) ^ (H + L))⁻¹ *
      fxChar a (-(headResidue a (w ++ v) * ξ)) else 0) =
    ((2 : ℂ) ^ H)⁻¹ * fxChar a (-(headResidue a w * ξ)) *
      Marked.shiftedFamily a (ones w) H L R ξ := by
  rw [Marked.shiftedFamily, sum_filter, mul_sum, mul_sum]
  refine sum_congr rfl fun v _ => ?_
  simp only [ones_append, show a ≤ ones w + ones v ↔ a - ones w ≤ ones v by omega]
  split
  · rw [head_phase_append, hw, pow_add, mul_inv]
    ring
  · rw [mul_zero, mul_zero]

theorem groupMass_head_families_fxDft {R : ℕ → Finset BWord}
    (hV : V ⊆ allWords H) (hJ : ∀ w ∈ V, ones w ∈ J)
    (hU : U ⊆ extend V L) (hR : ∀ w ∈ V, R (ones w) ⊆ allWords L)
    (hmem : ∀ w ∈ V, ∀ v ∈ allWords L, w ++ v ∈ U ↔ v ∈ R (ones w))
    (hD : H + L ≤ D) (ha : a ≤ D) (hξ : IsUnit ξ) :
    ((3 : ℂ) ^ D)⁻¹ * fxDft D (fun y => (groupMass D U y : ℂ))
        (3 ^ (D - a) * (ξ.val : ResidueGroup D)) =
      ∑ d ∈ J, (((2 : ℂ) ^ H)⁻¹ *
        ∑ w ∈ V with ones w = d, fxChar a (-(headResidue a w * ξ))) *
          Marked.shiftedFamily a d H L (R d) ξ := by
  rw [groupMass_fxDft (hU.trans (extend_subset hV L)) hD ha hξ, sum_filter,
    sum_head_families hU hR hmem, ← sum_fiberwise_of_maps_to (s := V) (g := ones) (t := J) hJ]
  refine sum_congr rfl fun d _ => ?_
  rw [mul_sum, sum_mul]
  refine sum_congr rfl fun w hw => ?_
  obtain ⟨hw', hd⟩ := mem_filter.mp hw
  subst d
  exact suffix_family_phase _ _ _ (mem_allWords.mp (hV hw'))

/-- The sum over terminal visits is taken inside each count. -/
theorem groupMass_head_families_sum_fxDft {ι : Type*}
    (hV : V ⊆ allWords H) (hJ : ∀ w ∈ V, ones w ∈ J)
    (I : Finset ι) (L : ι → ℕ) (U : ι → Finset BWord) (R : ι → ℕ → Finset BWord)
    (hU : ∀ i ∈ I, U i ⊆ extend V (L i))
    (hR : ∀ i ∈ I, ∀ w ∈ V, R i (ones w) ⊆ allWords (L i))
    (hmem : ∀ i ∈ I, ∀ w ∈ V, ∀ v ∈ allWords (L i), w ++ v ∈ U i ↔ v ∈ R i (ones w))
    (hD : ∀ i ∈ I, H + L i ≤ D) (ha : a ≤ D) (hξ : IsUnit ξ) :
    ((3 : ℂ) ^ D)⁻¹ * fxDft D (fun y => ((∑ i ∈ I, groupMass D (U i) y : ℝ) : ℂ))
        (3 ^ (D - a) * (ξ.val : ResidueGroup D)) =
      ∑ d ∈ J, (((2 : ℂ) ^ H)⁻¹ *
        ∑ w ∈ V with ones w = d, fxChar a (-(headResidue a w * ξ))) *
          ∑ i ∈ I, Marked.shiftedFamily a d H (L i) (R i d) ξ := by
  have h := normalized_fxDft_sum I (fun _ => 1) (fun i => groupMass D (U i))
    (3 ^ (D - a) * (ξ.val : ResidueGroup D))
  simp only [one_mul, Complex.ofReal_one] at h
  refine h.trans ?_
  simp only [mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [groupMass_head_families_fxDft hV hJ (hU i hi) (hR i hi) (hmem i hi) (hD i hi) ha hξ]
  simp only [mul_sum]

/-- At a fixed terminal count, the cutoff can be moved to the outer visit index. -/
theorem groupMass_visits_fxDft (hV : V ⊆ allWords H) (hJ : ∀ w ∈ V, ones w ∈ J)
    (I : Finset ℕ) (L : ℕ → ℕ) (U : ℕ → Finset BWord) (R : ℕ → ℕ → Finset BWord)
    (hU : ∀ i ∈ I, U i ⊆ extend V (L i))
    (hR : ∀ i ∈ I, ∀ w ∈ V, R i (ones w) ⊆ allWords (L i))
    (hmem : ∀ i ∈ I, ∀ w ∈ V, ∀ v ∈ allWords (L i), w ++ v ∈ U i ↔ v ∈ R i (ones w))
    (hcount : ∀ i ∈ I, ∀ d ∈ J, ∀ v ∈ R i d, d + ones v = i)
    (hD : ∀ i ∈ I, H + L i ≤ D) (ha : a ≤ D) (hξ : IsUnit ξ) :
    ((3 : ℂ) ^ D)⁻¹ * fxDft D (fun y => ((∑ i ∈ I, groupMass D (U i) y : ℝ) : ℂ))
        (3 ^ (D - a) * (ξ.val : ResidueGroup D)) =
      ∑ d ∈ J, (((2 : ℂ) ^ H)⁻¹ *
        ∑ w ∈ V with ones w = d, fxChar a (-(headResidue a w * ξ))) *
          ∑ i ∈ I with a ≤ i, ((2 : ℂ) ^ L i)⁻¹ * ∑ v ∈ R i d,
            fxChar a (-(headResidue a v * (3 ^ d * (ξ * 2⁻¹ ^ H)))) := by
  rw [groupMass_head_families_sum_fxDft hV hJ I L U R hU hR hmem hD ha hξ]
  refine sum_congr rfl fun d hd => congrArg₂ (· * ·) rfl ?_
  rw [sum_filter]
  refine sum_congr rfl fun i hi => ?_
  rw [Marked.shiftedFamily, sum_filter, mul_sum]
  by_cases hai : a ≤ i
  · rw [ite_eq_left hai, mul_sum]
    refine sum_congr rfl fun v hv => ?_
    have := hcount i hi d hd v hv
    rw [ite_eq_left (show a - d ≤ ones v by omega)]
  · rw [ite_eq_right hai]
    refine sum_eq_zero fun v hv => ?_
    have := hcount i hi d hd v hv
    rw [ite_eq_right (show ¬a - d ≤ ones v by omega), mul_zero]

end CollatzLocal.Five
end
