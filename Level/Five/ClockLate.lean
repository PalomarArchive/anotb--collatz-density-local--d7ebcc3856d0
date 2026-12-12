module

public import Level.Five.ClockLevel
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# A common terminal visit window

At parent length S the low precision is the ceiling of S/2048.
The upper visit index includes a margin of sqrt(S log S) in the binary
walk. The total length is unique for each admissible odd count.
-/

@[expose] public section
namespace CollatzLocal.Five

open CollatzPosDens.Level.FixedTime

noncomputable def lateEll (N t : ℕ) (S : ℝ) (d : ℕ) : ℝ := clockLevel N t - S + L3 * d

noncomputable def lateK (S : ℝ) : ℕ := ⌈S / 2048⌉₊

noncomputable def lateWidth (S : ℝ) : ℝ := Real.sqrt (S * Real.log S)

noncomputable def lateH (S ℓ : ℝ) : ℕ := ⌈(ℓ + lateWidth S) / clockGamma⌉₊

noncomputable def lateB (ℓ : ℝ) (D : ℕ) : ℕ := ⌈ℓ + L3 * D⌉₊

structure LateTarget (S ℓ : ℝ) : Prop where
  start : 2 ^ 31 ≤ S
  lo : 0.011 * S ≤ ℓ
  hi : ℓ ≤ 0.050 * S

theorem lateTarget_of_count {S : ℝ} {N t d : ℕ} (hs : 2 ^ 31 ≤ S)
    (hL : 0.2243 * S ≤ clockLevel N t) (hU : clockLevel N t ≤ 0.2517 * S)
    (hw : |(d : ℝ) - S / 2| ≤ 54 * Real.sqrt S * max 1 (Real.sqrt (S / 2 ^ 65))) :
    LateTarget S (lateEll N t S d) := by
  obtain ⟨lo, hi⟩ := clock_visit_level hL hU (le_trans (by norm_num) hs) hw
  unfold lateEll
  exact ⟨hs, by linarith only [lo], by linarith only [hi]⟩

/-- A bound for the logarithm at X gives a linear bound above X. -/
theorem late_log_bound {S X c : ℝ} (hX : 0 < X) (hs : X ≤ S)
    (hc : 1 ≤ c) (hlog : Real.log X ≤ c) :
    Real.log S ≤ c * (S / X) := by
  have hs0 := hX.trans_le hs
  have h := Real.log_le_sub_one_of_pos (div_pos hs0 hX)
  rw [Real.log_div hs0.ne' hX.ne'] at h
  have hratio : 1 ≤ S / X := (one_le_div hX).mpr hs
  linarith only [h, hlog, mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr hratio)]

theorem lateWidth_le {S : ℝ} (hs : 2 ^ 31 ≤ S) : lateWidth S ≤ 0.00011 * S := by
  have hlog : Real.log ((2 : ℝ) ^ 31) ≤ 22 := by
    rw [Real.log_pow]
    push_cast
    linarith only [Real.log_two_lt_d9]
  have h := late_log_bound (by positivity) hs (by norm_num) hlog
  have hs0 : 0 ≤ S := le_trans (by positivity) hs
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  linarith only [mul_le_mul_of_nonneg_left h hs0, sq_nonneg S]

theorem lateWidth_nonneg (S : ℝ) : 0 ≤ lateWidth S := Real.sqrt_nonneg _

theorem lateK_bounds {S : ℝ} (hs : 2 ^ 31 ≤ S) :
    S / 2048 ≤ (lateK S : ℝ) ∧ (lateK S : ℝ) ≤ 0.000489 * S := by
  have hs0 : 0 ≤ S := le_trans (by positivity) hs
  refine ⟨Nat.le_ceil _, ?_⟩
  have h : (lateK S : ℝ) < S / 2048 + 1 := Nat.ceil_lt_add_one (by positivity)
  linarith only [hs, h]

theorem lateK_min {S : ℝ} (hs : 2 ^ 31 ≤ S) : 2 ^ 20 ≤ lateK S := by
  have h : (2 : ℝ) ^ 20 ≤ lateK S := by linarith only [hs, (lateK_bounds hs).1]
  exact_mod_cast h

namespace LateTarget

variable {S ℓ : ℝ}

theorem nonneg (h : LateTarget S ℓ) : 0 ≤ ℓ := by linarith only [h.start, h.lo]

theorem gap (h : LateTarget S ℓ) :
    0.0107 * S ≤ ℓ - clockGamma * lateK S := by
  have hk := (lateK_bounds h.start).2
  have hh := mul_le_mul_of_nonneg_right clockGamma_bounds.2.le (Nat.cast_nonneg (lateK S))
  linarith only [h.lo, h.start, hk, hh]

theorem horizon (h : LateTarget S ℓ) :
    ℓ + lateWidth S ≤ (lateH S ℓ : ℝ) * clockGamma ∧
    (lateH S ℓ : ℝ) * clockGamma ≤ ℓ + lateWidth S + clockGamma := by
  have hn := div_nonneg (add_nonneg h.nonneg (lateWidth_nonneg S)) clockGamma_pos.le
  refine ⟨(div_le_iff₀ clockGamma_pos).mp (Nat.le_ceil _), ?_⟩
  have hi : (lateH S ℓ : ℝ) < (ℓ + lateWidth S) / clockGamma + 1 :=
    Nat.ceil_lt_add_one hn
  have ht : ((lateH S ℓ : ℝ) - 1) * clockGamma ≤ ℓ + lateWidth S :=
    (le_div_iff₀ clockGamma_pos).mp (by linarith only [hi])
  linarith only [ht]

theorem indices (h : LateTarget S ℓ) :
    lateK S < lateH S ℓ ∧ (lateH S ℓ : ℝ) ≤ 0.122 * S := by
  obtain ⟨hl, hu⟩ := h.horizon
  constructor
  · have ht : (lateK S : ℝ) < lateH S ℓ := by
      apply (mul_lt_mul_iff_of_pos_left clockGamma_pos).mp
      linarith only [h.start, h.gap, hl, lateWidth_nonneg S]
    exact_mod_cast ht
  · have hh := mul_le_mul_of_nonneg_left clockGamma_bounds.1.le (Nat.cast_nonneg (lateH S ℓ))
    linarith only [h.start, h.hi, lateWidth_le h.start, hu, hh, clockGamma_bounds.2]

theorem visit (h : LateTarget S ℓ) (D : ℕ) :
    ℓ ≤ (lateB ℓ D : ℝ) - L3 * D ∧ (lateB ℓ D : ℝ) - L3 * D < ℓ + 1 := by
  have h3 : 0 ≤ L3 := Real.logb_nonneg (by norm_num) (by norm_num)
  have hn : 0 ≤ ℓ + L3 * D := add_nonneg h.nonneg (by positivity)
  have hlo : ℓ + L3 * D ≤ (lateB ℓ D : ℝ) := Nat.le_ceil _
  have hhi : (lateB ℓ D : ℝ) < ℓ + L3 * D + 1 := Nat.ceil_lt_add_one hn
  constructor <;> linarith only [hlo, hhi]

theorem length_eq_iff (h : LateTarget S ℓ) {B D : ℕ} :
    B = lateB ℓ D ↔ ℓ ≤ (B : ℝ) - L3 * D ∧ (B : ℝ) - L3 * D < ℓ + 1 := by
  constructor
  · rintro rfl
    exact h.visit D
  rintro ⟨hlo, hhi⟩
  obtain ⟨l, u⟩ := h.visit D
  have h₁ : (B : ℝ) < ((lateB ℓ D + 1 : ℕ) : ℝ) := by
    push_cast
    linarith only [l, hhi]
  have h₂ : (lateB ℓ D : ℝ) < ((B + 1 : ℕ) : ℝ) := by
    push_cast
    linarith only [u, hlo]
  have h₁' := Nat.cast_lt.mp h₁
  have h₂' := Nat.cast_lt.mp h₂
  omega

theorem length_le (h : LateTarget S ℓ) {D : ℕ} (hd : D ≤ lateH S ℓ) :
    (lateB ℓ D : ℝ) ≤ 0.245 * S := by
  have hd' : (D : ℝ) ≤ 0.122 * S := le_trans (Nat.cast_le.mpr hd) h.indices.2
  have ha : L3 ≤ 1.585 := by
    have hγ := clockGamma_bounds.1
    unfold clockGamma at hγ
    linarith only [hγ]
  linarith only [h.start, h.hi, (h.visit D).2, hd',
    mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg D)]

/-- Every term with count D above the lower band endpoint contains the head. -/
theorem head_le (h : LateTarget S ℓ) {m n D : ℕ}
    (hn : (n : ℝ) ≤ 1.04 * m) (hm : m < D) (hd : D ≤ lateH S ℓ) :
    ⌈1.585 * (n : ℝ)⌉₊ ≤ lateB ℓ D := by
  have ha : 1.584 ≤ L3 := by
    have hγ := clockGamma_bounds.2
    unfold clockGamma at hγ
    linarith only [hγ]
  have hm' : (m : ℝ) ≤ D := Nat.cast_le.mpr hm.le
  have hd' : (D : ℝ) ≤ 0.122 * S := le_trans (Nat.cast_le.mpr hd) h.indices.2
  apply Nat.ceil_mono
  linarith only [h.start, h.lo, hm', hn, hd',
    mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg D)]

theorem suffix_excess (h : LateTarget S ℓ) {D : ℕ} (hd : D ≤ lateH S ℓ) :
    2 * ((D : ℝ) - (lateB ℓ D : ℝ) / 2) ≤ lateWidth S + clockGamma := by
  have hu := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd) clockGamma_pos.le).trans h.horizon.2
  unfold clockGamma at hu ⊢
  linarith only [hu, (h.visit D).1]

end LateTarget

end CollatzLocal.Five
end
