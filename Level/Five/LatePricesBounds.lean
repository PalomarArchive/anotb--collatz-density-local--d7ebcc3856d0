module

public import Level.Five.LateSchedule
import Mathlib.Tactic.GCongr

/-!
# Late comparison prices at a moving scale

For the first column, take fourth powers before inserting the endpoint
bounds. The two powers of the histogram estimate, the three powers of
the logarithm and the four powers of the length ratio use up exactly
the nine powers of the precision.
-/

@[expose] public section
namespace CollatzLocal.Five.LatePrices

open LateSchedule

noncomputable def K (j : ℕ) : ℝ := 84 * scale j

noncomputable def g (j k : ℕ) : ℝ :=
  384000 * (Real.log (lateLength j)) ^ (3 / 4 : ℝ) * (k : ℝ) ^ (-9 / 4 : ℝ)

noncomputable def h (k : ℕ) : ℝ := 90 / (k : ℝ) ^ 2

noncomputable def kA (j : ℕ) : ℕ := ⌈0.059 * (lateLength j : ℝ)⌉₊
noncomputable def kT (j : ℕ) : ℕ := lateK (lateLength j)
noncomputable def kM (j : ℕ) : ℕ := ⌈(lateLength j : ℝ) / 65536⌉₊

/-- Price in (7), with parent mass a. -/
noncomputable def E (j : ℕ) (a : ℝ) : ℝ :=
  2 * Real.sqrt (K j * a) * g j (kA j) + K j * (2 * h (kA j) + 5 * p j)

/-- Price in (8), with parent mass a and projection at precision k. -/
noncomputable def D (j : ℕ) (a : ℝ) (k : ℕ) : ℝ :=
  Real.sqrt (K j * a) * g j k + K j * (h k + 3 * p j)

theorem K_pos (j : ℕ) : 0 < K j := mul_pos (by norm_num) (scale_pos j)

theorem log_nonneg (j : ℕ) : 0 ≤ Real.log (lateLength j) :=
  Real.log_nonneg (le_trans (by norm_num) (length_min j))

theorem g_nonneg (j k : ℕ) : 0 ≤ g j k := by
  have hl := log_nonneg j
  unfold g
  positivity

theorem h_nonneg (k : ℕ) : 0 ≤ h k := by unfold h; positivity

theorem E_nonneg (j : ℕ) (a : ℝ) : 0 ≤ E j a := by
  have hK := K_pos j
  have hp := p_pos j
  have hg := g_nonneg j (kA j)
  have hh := h_nonneg (kA j)
  unfold E
  positivity

theorem D_nonneg (j k : ℕ) (a : ℝ) : 0 ≤ D j a k := by
  have hK := K_pos j
  have hp := p_pos j
  have hg := g_nonneg j k
  have hh := h_nonneg k
  unfold D
  positivity

/-- Upper bounds on the two normalized columns in the late price table. -/
structure Columns (j k : ℕ) (b G H : ℝ) : Prop where
  first : Real.sqrt (K j / b) * g j k ≤ G
  second : K j * h k / b ≤ H

variable {j k : ℕ} {b G H L A c y : ℝ}

theorem Columns.mono {G' H' : ℝ} (t : Columns j k b G H) (hg : G ≤ G') (hh : H ≤ H') :
    Columns j k b G' H' := ⟨t.first.trans hg, t.second.trans hh⟩

theorem Columns.unscale (t : Columns j k b (G / y) (H / y)) (hy : 1 ≤ y)
    (hg : 0 ≤ G) (hh : 0 ≤ H) : Columns j k b G H :=
  t.mono (div_le_self hg hy) (div_le_self hh hy)

theorem g_fourth (j k : ℕ) :
    (g j k) ^ 4 = 384000 ^ 4 * (Real.log (lateLength j)) ^ 3 / (k : ℝ) ^ 9 := by
  unfold g
  rw [show (-9 / 4 : ℝ) = -(9 / 4) by ring, Real.rpow_neg (by positivity),
    ← div_eq_mul_inv, div_pow, mul_pow, ← Real.rpow_mul_natCast (log_nonneg j),
    ← Real.rpow_mul_natCast (Nat.cast_nonneg (α := ℝ) k),
    show (3 / 4 : ℝ) * ((4 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
    show (9 / 4 : ℝ) * ((4 : ℕ) : ℝ) = ((9 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast, Real.rpow_natCast]

private theorem first_scaled (hb : 0 < b) (hy : 0 < y) (hc : 0 < c)
    (hG : 0 ≤ G) (hA : K j / b ≤ A * y) (hL : Real.log (lateLength j) ≤ L * y)
    (hk : c * y ≤ k) (ht : A ^ 2 * (384000 ^ 4 * L ^ 3) ≤ G ^ 4 * c ^ 9) :
    Real.sqrt (K j / b) * g j k ≤ G / y := by
  have ha := div_nonneg (K_pos j).le hb.le
  have hl := log_nonneg j
  have hk' : (0 : ℝ) < k := (mul_pos hc hy).trans_le hk
  rw [le_div_iff₀ hy]
  apply le_of_pow_le_pow_left₀ (n := 4) (by decide) hG
  have hs : Real.sqrt (K j / b) ^ 4 = (K j / b) ^ 2 := by
    rw [show 4 = 2 * 2 by decide, pow_mul, Real.sq_sqrt ha]
  rw [mul_pow, mul_pow, hs, g_fourth, ← mul_div_assoc, div_mul_eq_mul_div,
    div_le_iff₀ (by positivity)]
  calc
    _ ≤ (A * y) ^ 2 * (384000 ^ 4 * (L * y) ^ 3) * y ^ 4 := by gcongr
    _ = A ^ 2 * (384000 ^ 4 * L ^ 3) * y ^ 9 := by ring
    _ ≤ G ^ 4 * c ^ 9 * y ^ 9 := mul_le_mul_of_nonneg_right ht (by positivity)
    _ = G ^ 4 * (c * y) ^ 9 := by ring
    _ ≤ G ^ 4 * (k : ℝ) ^ 9 := by gcongr

private theorem second_scaled (hy : 0 < y) (hc : 0 < c)
    (hH : 0 ≤ H) (hA : K j / b ≤ A * y) (hk : c * y ≤ k)
    (ht : A * 90 ≤ H * c ^ 2) : K j * h k / b ≤ H / y := by
  have hk' : (0 : ℝ) < k := (mul_pos hc hy).trans_le hk
  rw [h, show K j * (90 / (k : ℝ) ^ 2) / b = K j / b * 90 / (k : ℝ) ^ 2 by ring,
    div_le_div_iff₀ (by positivity) hy]
  calc
    _ ≤ A * y * 90 * y := by gcongr
    _ = A * 90 * y ^ 2 := by ring
    _ ≤ H * c ^ 2 * y ^ 2 := mul_le_mul_of_nonneg_right ht (by positivity)
    _ = H * (c * y) ^ 2 := by ring
    _ ≤ H * (k : ℝ) ^ 2 := by gcongr

theorem columns_scaled (hb : 0 < b) (hy : 0 < y) (hc : 0 < c)
    (hG : 0 ≤ G) (hH : 0 ≤ H) (hA : K j / b ≤ A * y)
    (hL : Real.log (lateLength j) ≤ L * y) (hk : c * y ≤ k)
    (ht : A ^ 2 * (384000 ^ 4 * L ^ 3) ≤ G ^ 4 * c ^ 9) (hu : A * 90 ≤ H * c ^ 2) :
    Columns j k b (G / y) (H / y) :=
  ⟨first_scaled hb hy hc hG hA hL hk ht, second_scaled hy hc hH hA hk hu⟩

end CollatzLocal.Five.LatePrices
end
