module

public import Level.Five.PrefixMarkMax
public import Level.Five.PrefixMarkShort
import Level.Dyadic.Center

/-!
# The first possible failure of the marked comparison

At the first depth where a marked coefficient beats the comparison
weight, choose a maximizing mark and frequency at that depth. The
comparison is then available through the current level, even on a cut
with zero ones. The short-skip estimate forces at least 165 skipped bits.
-/

@[expose] public section
namespace CollatzLocal.Five.Marked
open CollatzPosDens Swap

/-- The part of the weight comparison used for short skips. -/
structure Comparison (W : ℕ → ℝ) : Prop where
  nonneg : ∀ s, 4 ≤ s → 0 ≤ W s
  first : W 4 ≤ 13 / 5
  growth : ∀ s d, 4 ≤ d → d ≤ s → W s ≤ t ^ (s - d) * W d

/-- At a failure the maximizing pair controls the current depth as well as earlier ones. -/
structure Peak (W : ℕ → ℝ) (s : ℕ) (x : ResidueGroup s) (f : ℕ → ℂ) : Prop where
  big : 15 ≤ s
  unit : IsUnit x
  bounded : Bounded f
  above : 1 < W s * ‖dft s x f‖
  lower : ∀ d, 4 ≤ d → d ≤ s → ∀ y : ResidueGroup d, IsUnit y → ∀ g : ℕ → ℂ, Bounded g →
    W d * ‖dft d y g‖ ≤ W s * ‖dft s x f‖

variable {W : ℕ → ℝ} {s : ℕ} {x : ResidueGroup s} {f : ℕ → ℂ}

theorem Comparison.early (hw : Comparison W) (h4 : Bound 4 0.30) (hs : 4 ≤ s) (ht : s ≤ 14)
    (hx : IsUnit x) (hf : Bounded f) : W s * ‖dft s x f‖ ≤ 1 := by
  have ht' : 1 ≤ t := by norm_num [t]
  have h : W s ≤ t ^ 10 * (13 / 5) := by
    refine (hw.growth s 4 le_rfl hs).trans ?_
    exact mul_le_mul (pow_le_pow_right₀ ht' (by omega)) hw.first
      (hw.nonneg 4 le_rfl) (pow_nonneg (zero_le_one.trans ht') _)
  refine (mul_le_mul h (h4.mono hs x hx f hf) (norm_nonneg _) ((hw.nonneg s hs).trans h)).trans ?_
  norm_num [t]

theorem Peak.slope (hp : Peak W s x f) (hw : Comparison W) :
    Slope s (W s / (W s * ‖dft s x f‖)) := by
  have hs : 4 ≤ s := (show 4 ≤ 15 by decide).trans hp.big
  exact Slope.of_peak hs hp.above.le (hw.nonneg s hs) hw.first (hw.growth s) hp.lower

theorem Peak.normalized (hp : Peak W s x f) :
    W s / (W s * ‖dft s x f‖) * ‖dft s x f‖ = 1 := by
  rw [div_mul_eq_mul_div, div_self (ne_of_gt (zero_lt_one.trans hp.above))]

/-- The centering argument and the common discount leave only the longer skips. -/
theorem Peak.long_skip (hp : Peak W s x f) (hw : Comparison W)
    (h2 : Bound 2 0.66) (h3 : Bound 3 0.45) :
    ∃ u : ℕ, 165 ≤ u ∧ 200 * (u + 1) < 317 * s ∧ ∃ a : ℤ, Odd a ∧
      2 ^ (u + 1) * |a| ≤ (3 : ℤ) ^ s ∧ IsUnit (a : ResidueGroup s) ∧
      x = 2 ^ u * (a : ResidueGroup s) := by
  have hs := hp.big
  obtain ⟨u, a, ha, hb, -, hu, he⟩ := Binary.center (by omega) x hp.unit
  refine ⟨u, ?_, (s0_le_iff.mp (s0_centered hs ha hb)).2, a, ha, hb, hu, he⟩
  by_contra! hlt
  have hc := (hp.slope hw).centered_discount hs h2 h3 (by omega : u ≤ 164)
    hp.unit he ha hb hp.bounded
  rw [hp.normalized] at hc
  norm_num at hc

/-- The maximum at the least failing depth gives the comparison hypotheses
for every continuation, including translated marks. -/
theorem Comparison.peak_of_failure (hw : Comparison W) (h4 : Bound 4 0.30)
    (hs : 4 ≤ s) (hx : IsUnit x) (hf : Bounded f) (hbad : 1 < W s * ‖dft s x f‖) :
    ∃ d, d ≤ s ∧ ∃ y : ResidueGroup d, ∃ g : ℕ → ℂ, Peak W d y g := by
  classical
  let bad (d : ℕ) := 4 ≤ d ∧ ∃ y : ResidueGroup d, IsUnit y ∧ ∃ g : ℕ → ℂ,
    Bounded g ∧ 1 < W d * ‖dft d y g‖
  have hb : bad s := ⟨hs, x, hx, f, hf, hbad⟩
  have he : ∃ d, bad d := ⟨s, hb⟩
  let d := Nat.find he
  obtain ⟨hd, y, hy, g, hg, hgt⟩ : bad d := Nat.find_spec he
  obtain ⟨z, hz, h, hh, hm⟩ := exists_peak d
  have hmax := hgt.trans_le (mul_le_mul_of_nonneg_left (hm y hy g hg) (hw.nonneg d hd))
  have ht : 15 ≤ d := by
    by_contra! ht
    exact hmax.not_ge (hw.early h4 hd (by omega) hz hh)
  refine ⟨d, Nat.find_min' he hb, z, h, ht, hz, hh, hmax, ?_⟩
  intro r hr hrd u hu m hm'
  rcases hrd.eq_or_lt with rfl | hlt
  · exact mul_le_mul_of_nonneg_left (hm u hu m hm') (hw.nonneg _ hr)
  refine le_trans ?_ hmax.le
  by_contra! hnext
  exact Nat.find_min he hlt ⟨hr, u, hu, m, hm', hnext⟩

/-- A possible violation at depth `s` forces a long centered skip at some depth up to `s`. -/
theorem Comparison.long_of_failure (hw : Comparison W)
    (h2 : Bound 2 0.66) (h3 : Bound 3 0.45) (h4 : Bound 4 0.30) (hs : 4 ≤ s)
    (hx : IsUnit x) (hf : Bounded f) (hbad : 1 < W s * ‖dft s x f‖) :
    ∃ d, d ≤ s ∧ ∃ y : ResidueGroup d, ∃ g : ℕ → ℂ, Peak W d y g ∧
      ∃ u : ℕ, 165 ≤ u ∧ 200 * (u + 1) < 317 * d ∧ ∃ a : ℤ, Odd a ∧
        2 ^ (u + 1) * |a| ≤ (3 : ℤ) ^ d ∧ IsUnit (a : ResidueGroup d) ∧
        y = 2 ^ u * (a : ResidueGroup d) := by
  obtain ⟨d, hd, y, g, hp⟩ := hw.peak_of_failure h4 hs hx hf hbad
  exact ⟨d, hd, y, g, hp, hp.long_skip hw h2 h3⟩

theorem Comparison.through_104 (hw : Comparison W)
    (h2 : Bound 2 0.66) (h3 : Bound 3 0.45) (h4 : Bound 4 0.30) (hs : 4 ≤ s)
    (ht : s ≤ 104) (hx : IsUnit x) (hf : Bounded f) : W s * ‖dft s x f‖ ≤ 1 := by
  by_contra! hb
  obtain ⟨d, hd, _, _, _, u, hu, hub, _⟩ := hw.long_of_failure h2 h3 h4 hs hx hf hb
  omega

end CollatzLocal.Five.Marked
end
