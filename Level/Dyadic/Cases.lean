module

public import Level.Dyadic.Core

/-!
# Parameters for long binary cuts

Two choices of a one-sided Hoeffding cutoff suffice at each of the three
powers. The integer threshold is the floor of the real cutoff, so no
rounding loss is needed in the exponent.
-/

@[expose] public section
namespace CollatzLocal.Binary
open Finset CollatzPosDens.Level.FixedTime

private theorem exp_cubic {x t : ℝ} (hx : 0 ≤ x) (ht : 6 * x ≤ t) :
    Real.exp (-t) * x^3 ≤ 1/64 := by
  have h₂ : 4 * x ≤ (Real.exp x)^2 := by
    calc
      _ ≤ (x + 1)^2 := by nlinarith only [sq_nonneg (x - 1)]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp x) _
  have h₆ : 64 * x^3 ≤ Real.exp t := by
    calc
      _ = (4 * x)^3 := by ring
      _ ≤ ((Real.exp x)^2)^3 := pow_le_pow_left₀ (by positivity) h₂ _
      _ = Real.exp (6 * x) := by
        rw [← pow_mul]
        simpa using (Real.exp_nat_mul x 6).symm
      _ ≤ _ := Real.exp_le_exp.mpr ht
  rw [Real.exp_neg, inv_mul_eq_div, div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
  linarith only [h₆]

private theorem tail_cubic {s u v : ℕ} {r : ℝ} (hu : 1 ≤ u) (hr : 0 ≤ r)
    (hcut : ∀ j : ℕ, v < j → (u : ℝ) / 2 + r < j)
    (he : 6 * ((s : ℝ) / 2^18) ≤ 2 * r^2 / u) :
    ((#{w ∈ allWords u | v < ones w} : ℕ) : ℝ) * ((s : ℝ) / 2^18)^3 ≤ (2 : ℝ)^u / 64 := by
  have hsub : #{w ∈ allWords u | v < ones w} ≤
      #{w ∈ allWords u | (u : ℝ) / 2 + r < ones w} := by
    apply card_le_card
    intro w hw
    obtain ⟨hm, hj⟩ := mem_filter.mp hw
    exact mem_filter.mpr ⟨hm, hcut _ hj⟩
  have hb := (Nat.cast_le (α := ℝ) |>.mpr hsub).trans (card_ones_gt_le hu hr)
  calc
    _ ≤ (2^u * Real.exp (-2 * r^2 / u)) * ((s : ℝ) / 2^18)^3 :=
      mul_le_mul_of_nonneg_right hb (by positivity)
    _ = (2 : ℝ)^u * (Real.exp (-(2 * r^2 / u)) * ((s : ℝ) / 2^18)^3) := by
      rw [_root_.mul_assoc, show -2 * r^2 / u = -(2 * r^2 / u) by ring]
    _ ≤ (2 : ℝ)^u * (1/64) :=
      mul_le_mul_of_nonneg_left (exp_cubic (by positivity) he) (by positivity)
    _ = _ := by ring

/-- The two skip ranges at powers one, two and three. The last inequality
charges all discarded words against the same cubic scale. -/
theorem cases_long {s u A : ℕ} (hA : 1 ≤ A) (hA' : A ≤ 3) (hs : 2 ^ (8 + 10 * A) < s)
    (hu : s < 256 * u) (hu' : 5 * u ≤ 8 * s) :
    ∃ (h v : ℕ) (c : ℝ), 3 ≤ h ∧ h ≤ 21 ∧ 0.18 ≤ c ∧ c ≤ 1 ∧ (2^(h-2))^2 ≤ u ∧
      2*((h : ℝ)+1) ≤ (0.9*c^A)^2 * 2^h ∧ 8*v ≤ 5*(u-100) ∧ (v : ℝ)+h+c*s ≤ s ∧
      ((#{w ∈ allWords u | v < ones w} : ℕ) : ℝ) * ((s : ℝ)/2^18)^3 ≤ (2 : ℝ)^u/64 := by
  have hs₀ : 2^18 < s := (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ))
    (show 18 ≤ 8+10*A by omega)).trans_lt hs
  norm_num at hs₀
  have hu₀ : (0 : ℝ) < u := by exact_mod_cast (show 0 < u by omega)
  by_cases hus : u < s
  · refine ⟨2+5*A, 9*u/16, 0.4, by omega, by omega, by norm_num, by norm_num,
      ?_, ?_, by omega, ?_, ?_⟩
    · interval_cases A <;> norm_num at hs ⊢ <;> omega
    · interval_cases A <;> norm_num
    · have hc : 5 * (9*u/16 + (2+5*A)) + 2*s ≤ 5*s := by omega
      have hc' : (5 : ℝ) * (((9*u/16 : ℕ) : ℝ) + ((2+5*A : ℕ) : ℝ)) + 2*s ≤ 5*s := by
        exact_mod_cast hc
      linarith only [hc']
    · refine tail_cubic (r := (u : ℝ) / 16) (by omega) (by positivity) ?_ ?_
      · intro j hj
        have hh : (9 : ℝ) * u < 16 * j := by exact_mod_cast (show 9*u < 16*j by omega)
        linarith only [hh]
      · have hu₁ : (s : ℝ) < 256 * u := by exact_mod_cast hu
        rw [show 2 * ((u : ℝ)/16)^2 / u = u/128 by field_simp; ring]
        linarith only [hu₀, hu₁]
  · refine ⟨6+5*A, 51*u/100, 0.18, by omega, by omega, by norm_num, by norm_num,
      ?_, ?_, by omega, ?_, ?_⟩
    · interval_cases A <;> norm_num at hs ⊢ <;> omega
    · interval_cases A <;> norm_num
    · have hc : 50 * (51*u/100 + (6+5*A)) + 9*s ≤ 50*s := by omega
      have hc' : (50 : ℝ) * (((51*u/100 : ℕ) : ℝ) + ((6+5*A : ℕ) : ℝ)) + 9*s ≤ 50*s := by
        exact_mod_cast hc
      linarith only [hc']
    · refine tail_cubic (r := (u : ℝ) / 100) (by omega) (by positivity) ?_ ?_
      · intro j hj
        have hh : (51 : ℝ) * u < 100 * j := by exact_mod_cast (show 51*u < 100*j by omega)
        linarith only [hh]
      · have hu₁ : (s : ℝ) ≤ u := by exact_mod_cast (le_of_not_gt hus)
        rw [show 2 * ((u : ℝ)/100)^2 / u = u/5000 by field_simp; ring]
        linarith only [hu₀, hu₁]

end CollatzLocal.Binary
end
