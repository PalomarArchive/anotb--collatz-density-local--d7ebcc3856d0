module

public import Level.Five.PrefixMark
public import Level.Five.SwapPriceDefs

/-!
# A uniform marked price at every first or second cut

At a maximum of the comparison function, the normalized cost at levels
at least four grows by at most `41 / 40` per consumed digit. The remaining
levels use the two small character bounds and the unit estimate.
-/

@[expose] public section
namespace CollatzLocal.Five.Marked
open CollatzPosDens Swap

/-- The normalization `P` is the weight at depth `s` divided by the running maximum. -/
structure Slope (s : ℕ) (P : ℝ) : Prop where
  nonneg : 0 ≤ P
  first : P ≤ 13 / 5 * t ^ (s - 4)
  cap : ∀ d, 4 ≤ d → d ≤ s → ∀ y : ResidueGroup d, IsUnit y → ∀ g : ℕ → ℂ, Bounded g →
    P * ‖dft d y g‖ ≤ t ^ (s - d)

theorem Slope.of_peak {s : ℕ} (hs : 4 ≤ s) {W : ℕ → ℝ} {V : ℝ}
    (hV : 1 ≤ V) (hW : 0 ≤ W s) (h4 : W 4 ≤ 13 / 5)
    (hslope : ∀ d, 4 ≤ d → d ≤ s → W s ≤ t ^ (s - d) * W d)
    (hcap : ∀ d, 4 ≤ d → d ≤ s → ∀ y : ResidueGroup d, IsUnit y → ∀ g : ℕ → ℂ, Bounded g →
      W d * ‖dft d y g‖ ≤ V) :
    Slope s (W s / V) := by
  have hpos : 0 < V := lt_of_lt_of_le zero_lt_one hV
  have ht : 0 ≤ t := by norm_num [t]
  refine ⟨div_nonneg hW hpos.le, ?_, ?_⟩
  · refine ((div_le_self hW hV).trans (hslope 4 le_rfl hs)).trans ?_
    rw [mul_comm (13 / 5 : ℝ)]
    exact mul_le_mul_of_nonneg_left h4 (pow_nonneg ht _)
  · intro d hd hds y hy g hg
    rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
    refine (mul_le_mul_of_nonneg_right (hslope d hd hds) (norm_nonneg _)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hcap d hd hds y hy g hg) (pow_nonneg ht _)

private theorem shallow {s i b : ℕ} {P F C : ℝ} (h : Slope s P) (hF : 0 ≤ F)
    (hc : F ≤ C) (hi : s - 4 + b ≤ i) (hb : 13 / 5 * C ≤ t ^ b * R (s - i)) (hr : 0 ≤ R (s - i)) :
    P * F ≤ t ^ i * R (s - i) := by
  have ht : 1 ≤ t := by norm_num [t]
  calc
    _ ≤ 13 / 5 * t ^ (s - 4) * C := mul_le_mul h.first hc hF (h.nonneg.trans h.first)
    _ = t ^ (s - 4) * (13 / 5 * C) := by ring
    _ ≤ t ^ (s - 4) * (t ^ b * R (s - i)) :=
      mul_le_mul_of_nonneg_left hb (pow_nonneg (zero_le_one.trans ht) _)
    _ ≤ _ := by
      rw [← mul_assoc, ← pow_add]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ht hi) hr

/-- Estimate (4) at the actual remaining depth, including every exhausted count. -/
theorem Slope.price_le {s : ℕ} {P : ℝ} (h : Slope s P) (hs : 4 ≤ s)
    (h2 : Bound 2 0.66) (h3 : Bound 3 0.45) {x : ResidueGroup s} (hx : IsUnit x)
    {f : ℕ → ℂ} (hf : Bounded f) (k i : ℕ) :
    P * price s k i x f ≤ t ^ i * R (s - i) := by
  have hr : 0 ≤ R (s - i) := by unfold R; split_ifs <;> norm_num
  by_cases hd : 4 ≤ s - i
  · have hi : i < s := by omega
    rw [price, ite_eq_left hi, continuation_eq hi.le, R, ite_eq_left hd, mul_one]
    have he := h.cap (s - i) hd (Nat.sub_le s i)
      _ ((unit_shift hx k).map (residueReduction (Nat.sub_le s i))) _ (hf.shift k)
    rwa [Nat.sub_sub_self hi.le] at he
  by_cases hthree : s - i = 3
  · have hb : Bound (s - i) 0.45 := by rwa [hthree]
    exact shallow (b := 1) h (price_nonneg ..) (hb.price_le (by omega) k hx hf)
      (by omega) (by norm_num [hthree, t, R]) hr
  by_cases htwo : s - i = 2
  · have hb : Bound (s - i) 0.66 := by rwa [htwo]
    exact shallow (b := 2) h (price_nonneg ..) (hb.price_le (by omega) k hx hf)
      (by omega) (by norm_num [htwo, t, R]) hr
  exact shallow (b := 3) h (price_nonneg ..) (hf.price_le_one s k i x)
    (by omega) (by norm_num [R, hd, hthree, htwo, t]) hr

end CollatzLocal.Five.Marked
end
