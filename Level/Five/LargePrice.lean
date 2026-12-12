module

public import Level.Five.LargeUpper
public import Level.Five.LargeTable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The three-slope inequality from 550 through 6000

For a given skip, select the checked interval containing it. Each
decreasing coefficient is evaluated at the smallest admissible depth
of the interval. Squared count prices add before taking a square root.
The remaining charges consist of the rotation errors and one upper tail.
-/

@[expose] public section
namespace CollatzLocal.Five.Large
open Weight

private theorem combine {x : Cell} (he : x.extra < 9900)
    (hs : x.hT ^ 2 + x.hB ^ 2 + x.hC ^ 2 < (9900 - x.extra) ^ 2)
    {D t b c u v w p : ℝ} (hd : 0 ≤ D)
    (ht : D ^ 2 * t ≤ ((x.hT : ℝ) / 10000) ^ 2)
    (hb : D ^ 2 * b ≤ ((x.hB : ℝ) / 10000) ^ 2)
    (hc : D ^ 2 * c ≤ ((x.hC : ℝ) / 10000) ^ 2)
    (hu : u ≤ (x.eT : ℝ) / 10000) (hv : v ≤ (x.eB : ℝ) / 10000)
    (hw : w ≤ (x.eC : ℝ) / 10000) (hp : p ≤ (x.hTail : ℝ) / 10000) :
    D * Real.sqrt (t + (b + c)) + (u + (v + w)) + p < 0.99 := by
  have hpos : 0 < (9900 - (x.extra : ℝ)) / 10000 :=
    div_pos (sub_pos.mpr (by exact_mod_cast he)) (by norm_num)
  have h : D * Real.sqrt (t + (b + c)) < (9900 - (x.extra : ℝ)) / 10000 := by
    rcases le_total (t + (b + c)) 0 with h0 | h0
    · rwa [Real.sqrt_eq_zero_of_nonpos h0, mul_zero]
    apply (sq_lt_sq₀ (mul_nonneg hd (Real.sqrt_nonneg _)) hpos.le).mp
    rw [mul_pow, Real.sq_sqrt h0]
    have hr := (Nat.cast_lt (α := ℝ)).mpr hs
    push_cast [Nat.cast_sub he.le] at hr
    linarith only [ht, hb, hc, hr]
  unfold Cell.extra at h
  push_cast at h
  linarith only [h, hu, hv, hw, hp]

/-- The full scalar cost (16) throughout any interval accepted by the checker. -/
theorem Cell.Valid.price {x : Cell} {k lo u M s : ℕ} (hx : x.Valid k lo)
    (hl : lo ≤ u) (hu : u ≤ x.hi) (hm : M = u + 15 - k) (hs : Medium.s₀ u ≤ s)
    {P : ℝ} (hP : P ≤ 13 / 5 * Swap.t ^ (s - 4)) :
    cost u k M s P < 0.99 := by
  obtain ⟨hy, hroot, ht, hb, hc, htail, he, hsum⟩ := hx
  have hsize := hroot.1
  have hstep : Medium.s₀ lo ≤ Medium.s₀ u := by unfold Medium.s₀; omega
  have hstep' := (Nat.cast_le (α := ℝ)).mpr hstep
  have hn : k + M ≤ x.hi + 15 := by omega
  obtain ⟨hL, hL'⟩ := hroot.le (by omega : lo + 15 - k ≤ M)
  have hwT : aT (Medium.s₀ u) ^ 2 ≤ (coeffSq (Medium.s₀ lo) 40).val := by
    rw [coeffSq_t hy]
    exact pow_le_pow_left₀ (aT_pos _).le (aT_antitone hstep') _
  have hwB : aB (Medium.s₀ u) ^ 2 ≤ (coeffSq (Medium.s₀ lo) 157).val := by
    rw [coeffSq_b hy]
    exact pow_le_pow_left₀ (aB_pos _).le (aB_antitone (by exact_mod_cast hy) hstep') _
  have hwC : (1 : ℝ) ^ 2 ≤ (Fraction.mk 1 1).val := by norm_num [Fraction.val]
  have hT := ht.le (by decide) slope40 t_gt_one.le hn hL hL' hwT
  have hB := hb.le (by decide) slope157 b_gt_one.le hn hL hL' hwB
  have hC := hc.le (by decide) slope462 c_gt_one.le hn hL hL' hwC
  simp only [one_pow, one_mul, mul_one] at hC
  have hQ := htail.le
  rw [pow_one] at hQ
  exact combine he hsum hL hT.1 hB.1 hC.1 hT.2 hB.2 hC.2
    ((high_tail (hstep.trans hs) hn hP).trans hQ)

theorem Covered.price {first last k u M s : ℕ} (h : Covered k first last)
    (hl : first ≤ u) (hu : u ≤ last) (hm : M = u + 15 - k) (hs : Medium.s₀ u ≤ s)
    {P : ℝ} (hP : P ≤ 13 / 5 * Swap.t ^ (s - 4)) :
    cost u k M s P < 0.99 := by
  obtain ⟨lo, x, h₁, h₂, hx⟩ := h u hl hu
  exact hx.price h₁ h₂ hm hs hP

theorem cost320 {u s : ℕ} (hl : 550 ≤ u) (hu : u ≤ 1000) (hs : Medium.s₀ u ≤ s)
    {P : ℝ} (hP : P ≤ 13 / 5 * Swap.t ^ (s - 4)) :
    cost u 320 (u - 305) s P < 1 :=
  (covered320.price hl hu (by omega : u - 305 = u + 15 - 320) hs hP).trans (by norm_num)

theorem cost440 {u s : ℕ} (hl : 1000 ≤ u) (hu : u ≤ 6000) (hs : Medium.s₀ u ≤ s)
    {P : ℝ} (hP : P ≤ 13 / 5 * Swap.t ^ (s - 4)) :
    cost u 440 (u - 425) s P < 1 :=
  (covered440.price hl hu (by omega : u - 425 = u + 15 - 440) hs hP).trans (by norm_num)

end CollatzLocal.Five.Large
end
