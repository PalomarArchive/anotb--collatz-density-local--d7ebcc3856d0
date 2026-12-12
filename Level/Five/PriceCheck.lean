module

public import Level.Five.PriceGrowth

/-!
# Integer test for a strict logarithmic growth increment

A band endpoint is in thousandths. The inverse exponent, mark price
and increment are in billionths. The strict test forces the truncated
difference in the natural-number expression to be positive.
-/

@[expose] public section

namespace FourRoute

open Finset Real
open scoped Pointwise
open Route (P loss)

/-- Cleared-denominator price test at the lower endpoint a. -/
def PriceCheck (a m R L G : ℕ) : Prop :=
  0 < R ∧ R < 1000000000 ∧ 0 < G ∧ G < 3 * L ∧
  8 * R * 1000000000 * ((204 * G + 2000) * (3 * L - G) + G * 1000000000) <
    (1000000000 - R) * (8 * R * (a * 1000000) - m * L * L) * (3 * L - G)

instance (a m R L G : ℕ) : Decidable (PriceCheck a m R L G) := by
  unfold PriceCheck
  infer_instance

private theorem price_clear {a m R L G : ℝ} (hR : 0 < R) (hG : G < 3 * L)
    (hc : 8 * R * 1000000000 * ((204 * G + 2000) * (3 * L - G) + G * 1000000000) <
      (1000000000 - R) * (8 * R * (a * 1000000) - m * L * L) * (3 * L - G)) :
    (1 - R / 1000000000) * m * (L / 1000000000) ^ 2 / (8 * (R / 1000000000)) +
      204 * (G / 1000000000) + G / 1000000000 / (3 * (L / 1000000000) - G / 1000000000) +
      0.000002 < (1 - R / 1000000000) * (a / 1000) := by
  have hT : 0 < 3 * L - G := sub_pos.mpr hG
  have hx : (1 - R / 1000000000) * (a / 1000) -
      (1 - R / 1000000000) * m * (L / 1000000000) ^ 2 / (8 * (R / 1000000000)) =
      (1000000000 - R) * (8 * R * (a * 1000000) - m * L * L) / (8 * R * 1000000000 ^ 2) := by
    field_simp
    ring
  have hy : 204 * (G / 1000000000) +
      G / 1000000000 / (3 * (L / 1000000000) - G / 1000000000) + 0.000002 =
      ((204 * G + 2000) * (3 * L - G) + G * 1000000000) / (1000000000 * (3 * L - G)) := by
    rw [show 3 * (L / 1000000000) - G / 1000000000 = (3 * L - G) / 1000000000 by ring]
    field_simp
    ring
  have hxy :
      ((204 * G + 2000) * (3 * L - G) + G * 1000000000) / (1000000000 * (3 * L - G)) <
      (1000000000 - R) * (8 * R * (a * 1000000) - m * L * L) / (8 * R * 1000000000 ^ 2) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    convert mul_lt_mul_of_pos_right hc (by norm_num : (0 : ℝ) < 1000000000) using 1 <;> ring
  rw [← hx, ← hy] at hxy
  linarith only [hxy]

theorem PriceCheck.valid {a m R L G : ℕ} (h : PriceCheck a m R L G) :
    let ρ := (R : ℝ) / 1000000000
    let t := (L : ℝ) / 1000000000
    let g := (G : ℝ) / 1000000000
    0 < ρ ∧ ρ < 1 ∧ g < 3 * t ∧
      (1 - ρ) * m * t ^ 2 / (8 * ρ) + 204 * g + g / (3 * t - g) + 0.000002 <
        (1 - ρ) * ((a : ℝ) / 1000) := by
  obtain ⟨hR, hR₁, _, hG, hc⟩ := h
  have hsub : m * L * L ≤ 8 * R * (a * 1000000) := by
    by_contra! hbad
    rw [Nat.sub_eq_zero_of_le hbad.le, mul_zero, zero_mul] at hc
    exact Nat.not_lt_zero _ hc
  have hR' : 0 < (R : ℝ) := by exact_mod_cast hR
  have hG' : (G : ℝ) < 3 * L := by exact_mod_cast hG
  have hR₁' : (R : ℝ) < 1000000000 := by exact_mod_cast hR₁
  refine ⟨by positivity, by linarith only [hR₁'], by linarith only [hG'], ?_⟩
  have hc' := (Nat.cast_lt (α := ℝ)).mpr hc
  push_cast [Nat.cast_sub hR₁.le, Nat.cast_sub hG.le, Nat.cast_sub hsub] at hc'
  exact price_clear hR' hG' hc'

/-- The integer test ensures a strict log increment for both signs of the shifts. -/
theorem PriceCheck.growth {a m R L G n : ℕ} (h : PriceCheck a m R L G)
    (hn : 60000 ≤ n) (hm : 317 * n ≤ 200 * (m - 22))
    {T A : Finset (ZMod (P n))} (hr : Realizes n m T ∨ Realizes n m (-T))
    (ha : A.Nonempty) (hd : (a : ℝ) / 1000 ≤ loss n A.card) :
    (G : ℝ) / 1000000000 < log ((A + T).card / (A.card : ℝ)) := by
  obtain ⟨hρ, hρ₁, hgap, hc⟩ := h.valid
  by_contra! hbound
  apply (not_le_of_gt (hc.trans_le (mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr hρ₁.le))))
  rcases hr with hr | hr
  · exact price_growth_le hn hm hr ha hρ hρ₁ hbound hgap
  · have hneg := price_growth_neg_le hn hm hr ha hρ hρ₁
      (g := (G : ℝ) / 1000000000) (t := (L : ℝ) / 1000000000)
    rw [neg_neg] at hneg
    exact hneg hbound hgap

theorem PriceCheck.drop {a m R L G n : ℕ} (h : PriceCheck a m R L G)
    (hn : 60000 ≤ n) (hm : 317 * n ≤ 200 * (m - 22))
    {T A : Finset (ZMod (P n))} (hr : Realizes n m T ∨ Realizes n m (-T))
    (ha : A.Nonempty) (hd : (a : ℝ) / 1000 ≤ loss n A.card) :
    loss n (A + T).card + (G : ℝ) / 1000000000 < loss n A.card := by
  have hT : T.Nonempty := by
    rcases hr with hr | hr
    · exact hr.1
    · simpa only [neg_neg] using hr.1.neg
  have hg := h.growth hn hm hr ha hd
  rw [← price_loss_drop hT ha] at hg
  linarith only [hg]

end FourRoute
end
