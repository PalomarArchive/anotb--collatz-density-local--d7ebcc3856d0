module

public import Level.Route.MDefs

/-!
# An upper estimate for nested destination sets

The last layer at the full mark budget receives its entire exponential
weight. Induction backwards over the remaining layers gives the
geometric ratio directly, including the case of zero growth.
-/

@[expose] public section

namespace FourRoute

open Finset Real
open Route.Moment (volume)

private theorem layer_ratio {t u : ℝ} (hu : 0 ≤ u) (hs : u < t) :
    (1 - exp (-t)) / (1 - exp (u - t)) ≤ 1 + u / (t - u) := by
  have ht : 0 < t - u := sub_pos.mpr hs
  have hz := (exp_pos (u - t)).le
  have h₁ : exp (u - t) - exp (-t) ≤ exp (u - t) * u := by
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-u)) hz
    rw [← Real.exp_add, show u - t + -u = -t by ring] at h
    linarith only [h]
  have h₂ : exp (u - t) * (t - u) ≤ 1 - exp (u - t) := by
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (t - u)) hz
    rw [← Real.exp_add, show u - t + (t - u) = 0 by ring, Real.exp_zero] at h
    linarith only [h]
  have h₃ : exp (u - t) * u ≤ u / (t - u) * (1 - exp (u - t)) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ ht]
    linarith only [mul_le_mul_of_nonneg_left h₂ hu]
  have hd : 0 < 1 - exp (u - t) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (sub_neg.mpr hs))
  rw [div_le_iff₀ hd]
  linarith only [h₁, h₃]

theorem price_ratio_le {t g : ℝ} (hg : 0 ≤ g) (hs : g / 3 < t) :
    (1 - exp (-t)) / (1 - exp (g / 3 - t)) ≤ 1 + g / (3 * t - g) := by
  have h := layer_ratio (by positivity) hs
  rwa [show t - g / 3 = (3 * t - g) / 3 by ring,
    div_div_div_cancel_right₀ (by norm_num : (3 : ℝ) ≠ 0)] at h

private theorem layer_mass {m : ℕ} {Y : Finset ℕ} {g B : ℝ} (t : ℝ) (k : ℕ)
    (hv : volume m Y ≤ B * exp (g * k / 3)) :
    (∑ y ∈ range (2 ^ m), if y ∈ Y then exp (-t * k) else 0) / 2 ^ m ≤
      B * exp ((g / 3 - t) * k) := by
  have hsub : (range (2 ^ m)).filter (fun y => y ∈ Y) ⊆ Y :=
    fun _ hy => (mem_filter.mp hy).2
  have hcard : (((range (2 ^ m)).filter (fun y => y ∈ Y)).card : ℝ) ≤ Y.card := by
    exact_mod_cast card_le_card hsub
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  calc
    _ ≤ (Y.card : ℝ) * exp (-t * k) / 2 ^ m :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcard (exp_pos _).le) (by positivity)
    _ = volume m Y * exp (-t * k) := by unfold volume; ring
    _ ≤ B * exp (g * k / 3) * exp (-t * k) := mul_le_mul_of_nonneg_right hv (exp_pos _).le
    _ = _ := by rw [mul_assoc, ← Real.exp_add, show g * k / 3 + -t * k =
        (g / 3 - t) * k by ring]

/-- For nested sets the final atom and all discounted layers can be paid
by the same geometric factor. The sets may contain points outside the cube. -/
theorem price_upper {m : ℕ} {Y : ℕ → Finset ℕ} {t g B : ℝ}
    (hg : 0 ≤ g) (hB : 0 ≤ B) (hs : g / 3 < t)
    (hnest : ∀ k < m, Y k ⊆ Y (k + 1))
    (hv : ∀ k ≤ m, volume m (Y k) ≤ B * exp (g * k / 3)) :
    ∃ F : ℕ → ℝ, (∀ y, 0 ≤ F y) ∧
      (∀ k ≤ m, ∀ y ∈ Y k, exp (-t * k) ≤ F y) ∧
      (∑ y ∈ range (2 ^ m), F y) / 2 ^ m ≤ B * ((1 - exp (-t)) / (1 - exp (g / 3 - t))) := by
  let C := (1 - exp (-t)) / (1 - exp (g / 3 - t))
  let W := fun k : ℕ => B * exp ((g / 3 - t) * k)
  let E := fun k y : ℕ => if y ∈ Y k then exp (-t * k) else 0
  have hd : 0 < 1 - exp (g / 3 - t) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (sub_neg.mpr hs))
  have hc : 1 ≤ C := by
    unfold C
    rw [le_div_iff₀ hd, one_mul]
    exact sub_le_sub_left (Real.exp_le_exp.mpr (by linarith only [hg])) _
  have hr : (1 - exp (-t)) + exp (g / 3 - t) * C ≤ C := by
    have h : C * (1 - exp (g / 3 - t)) = 1 - exp (-t) := div_mul_cancel₀ _ hd.ne'
    linarith only [h]
  have hw (k : ℕ) : 0 ≤ W k := mul_nonneg hB (exp_pos _).le
  have he (k y : ℕ) : 0 ≤ E k y := by
    dsimp [E]
    split <;> positivity
  have hmass (k : ℕ) (hk : k ≤ m) : (∑ y ∈ range (2 ^ m), E k y) / 2 ^ m ≤ W k :=
    layer_mass t k (hv k hk)
  have ht : 0 < t := lt_of_le_of_lt (by positivity) hs
  have ha : 0 ≤ 1 - exp (-t) := sub_nonneg.2 (Real.exp_le_one_iff.2 (by linarith))
  let Good := fun k : ℕ => ∃ F : ℕ → ℝ, (∀ y, 0 ≤ F y) ∧
    (∀ r, k ≤ r → r ≤ m → ∀ y ∈ Y r, exp (-t * r) ≤ F y) ∧
    (∑ y ∈ range (2 ^ m), F y) / 2 ^ m ≤ W k * C
  have hlast : Good m := by
    refine ⟨E m, he m, ?_, (hmass m le_rfl).trans (le_mul_of_one_le_right (hw m) hc)⟩
    intro r hr₁ hr₂ y hy
    obtain rfl := le_antisymm hr₁ hr₂
    simp only [E, ite_eq_left hy, le_refl]
  have hstep (k : ℕ) (hk : k < m) (ih : Good (k + 1)) : Good k := by
    obtain ⟨F, hF, hhit, hsum⟩ := ih
    refine ⟨fun y => F y + (1 - exp (-t)) * E k y,
      fun y => add_nonneg (hF y) (mul_nonneg ha (he k y)), ?_, ?_⟩
    · intro r hkr hrm y hy
      rcases hkr.eq_or_lt with h | h
      · subst r
        have hnext := hhit (k + 1) le_rfl hk y (hnest k hk hy)
        rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one, Real.exp_add] at hnext
        simp only [E, ite_eq_left hy]
        linarith only [hnext]
      · exact (hhit r h hrm y hy).trans (le_add_of_nonneg_right (mul_nonneg ha (he k y)))
    · have hsuc : W (k + 1) = W k * exp (g / 3 - t) := by
        dsimp [W]
        rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one, Real.exp_add, mul_assoc]
      rw [sum_add_distrib, ← mul_sum, add_div, mul_div_assoc]
      refine (add_le_add hsum (mul_le_mul_of_nonneg_left (hmass k hk.le) ha)).trans ?_
      rw [hsuc]
      linarith only [mul_le_mul_of_nonneg_left hr (hw k)]
  have hzero : Good 0 :=
    Nat.decreasingInduction (motive := fun k _ => Good k) hstep hlast (Nat.zero_le m)
  obtain ⟨F, hF, hhit, hsum⟩ := hzero
  refine ⟨F, hF, fun r hr y hy => hhit r (Nat.zero_le r) hr y hy, ?_⟩
  simpa only [W, C, Nat.cast_zero, mul_zero, Real.exp_zero, mul_one] using hsum

end FourRoute
end
