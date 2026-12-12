module

public import Level.Five.KrawPhaseEnergy

/-!
# The signed count expansion at a unit frequency

At fixed count l the frequency on the last block is multiplied by
three to the power l. The earlier unrestricted bits supply a binomial
coefficient. Splitting off the first bit of the last block gives the
difference of two such coefficients, and hence the count expansion.
-/

@[expose] public section
namespace CollatzLocal.Five.Kraw
open Finset CollatzLocal.Binary CollatzPosDens.Level.FixedTime

/-- The signed mass at suffix count l, with the full fair-word normalization. -/
noncomputable def countMass (M r l : ℕ) (b : ZMod (2 ^ (r + 1))) : ℂ :=
  ((2 : ℂ) ^ M)⁻¹ * ∑ v ∈ part M l, ZMod.stdAddChar (b * (num v : ZMod (2 ^ (r + 1))))

private theorem free_sum (m d l : ℕ) (z : ℂ) :
    (∑ u ∈ allWords m, if ones u + d = l then z else 0) =
      ((if d ≤ l then (m.choose (l - d) : ℝ) else 0 : ℝ) : ℂ) * z := by
  by_cases hd : d ≤ l
  · have he : (allWords m).filter (fun u => ones u + d = l) =
        (allWords m).filter (fun u => ones u = l - d) := by
      refine filter_congr fun u _ => ?_
      omega
    rw [← sum_filter, he, sum_const, nsmul_eq_mul, bin_card, ite_eq_left hd,
      Complex.ofReal_natCast]
  · rw [ite_eq_right hd, Complex.ofReal_zero, zero_mul]
    exact sum_eq_zero fun u _ => ite_eq_right (by omega : ones u + d ≠ l)

private theorem countMass_words {M r : ℕ} (hM : r + 1 ≤ M) (l : ℕ)
    {b : ZMod (2 ^ (r + 1))} (hb : IsUnit b) :
    countMass M r l b = ∑ v ∈ allWords r,
      ((((2 : ℝ) ^ (r + 1))⁻¹ *
        ∑ i ∈ range (r + 1), K r (ones v) i * Tilt.D M (i + 1) l : ℝ) : ℂ) *
        ZMod.stdAddChar (b * 3 ^ l * residue (r + 1) v) := by
  have hx : IsUnit (b * 3 ^ l) := hb.mul ((three_unit _).pow l)
  have hc (w : BWord) :
      (if ones w = l then ZMod.stdAddChar (b * (num w : ZMod (2 ^ (r + 1)))) else 0) =
        if ones w = l then ZMod.stdAddChar (b * 3 ^ l * residue (r + 1) w) else 0 := by
    by_cases hw : ones w = l
    · rw [ite_eq_left hw, ite_eq_left hw, ← hw, mul_assoc, residue_num]
    · rw [ite_eq_right hw, ite_eq_right hw]
  have hs (f : BWord → ℂ) :
      ∑ w ∈ allWords M, f w =
        ∑ u ∈ allWords (M - 1 - r), ∑ w ∈ allWords (r + 1), f (u ++ w) := by
    rw [← sum_words_append, show M - 1 - r + (r + 1) = M by omega]
  rw [countMass, part, sum_filter]
  simp_rw [hc]
  rw [hs, sum_comm, sum_words_cons, ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun v hv => ?_
  have hv₀ : (false :: v).length = r + 1 := by simp [mem_allWords.mp hv]
  have hv₁ : (true :: v).length = r + 1 := by simp [mem_allWords.mp hv]
  simp_rw [ones_append, residue_append _ _ _ hv₀, residue_append _ _ _ hv₁]
  rw [free_sum, free_sum, residue_false, phase_true hx hv, show ones (false :: v) = ones v by
    simp [ones], show ones (true :: v) = ones v + 1 by simp [ones],
    ← word_mass_choose hM (mem_range_succ_iff.mp (ones_mem hv)) l]
  push_cast
  ring

/-- Equation (8), with the same suffix count in the orbit and in the coefficient. -/
theorem countMass_eq {M r : ℕ} (hM : r + 1 ≤ M) (l : ℕ)
    {b : ZMod (2 ^ (r + 1))} (hb : IsUnit b) :
    countMass M r l b =
      (2 : ℂ)⁻¹ * ∑ i ∈ range (r + 1), U r i (b * 3 ^ l) * (Tilt.D M (i + 1) l : ℂ) := by
  rw [countMass_words hM l hb]
  simp only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_ofNat,
    Complex.ofReal_sum, U, pow_succ (2 : ℂ) r, mul_inv_rev, mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun v _ => ?_
  ring

/-- A mark depending only on the suffix count may be taken outside its count class. -/
theorem countMass_group (M r : ℕ) (b : ZMod (2 ^ (r + 1))) (f : ℕ → ℂ) :
    ((2 : ℂ) ^ M)⁻¹ * ∑ v ∈ allWords M,
      ZMod.stdAddChar (b * (num v : ZMod (2 ^ (r + 1)))) * f (ones v) =
      ∑ l ∈ range (M + 1), countMass M r l b * f l := by
  rw [← sum_fiberwise_of_maps_to (s := allWords M) (g := ones) (t := range (M + 1))
    (fun _ hw => ones_mem hw), mul_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [countMass, mul_assoc, sum_mul]
  congr 1
  exact sum_congr rfl fun v hv => by rw [(mem_filter.mp hv).2]

end CollatzLocal.Five.Kraw
end
