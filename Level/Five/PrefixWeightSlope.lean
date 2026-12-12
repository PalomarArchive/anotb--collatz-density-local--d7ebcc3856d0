module

public import Level.Five.PrefixWeightLines
public import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Concavity and growth of the comparison weight

When two equal-length logarithmic increments overlap, compare their
disjoint outer pieces. The slope order then gives the same translated
ratio estimate as in the disjoint case.
-/

@[expose] public section

namespace CollatzLocal.Five.Weight

open Swap Real

theorem log_concave : ConcaveOn ℝ Set.univ (fun x => log (curve x)) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ u v hu hv huv
  simp only [smul_eq_mul]
  let z := u * x + v * y
  refine (add_le_add (mul_le_mul_of_nonneg_left (support z x) hu)
    (mul_le_mul_of_nonneg_left (support z y) hv)).trans_eq ?_
  dsimp only [z]
  linear_combination (log (curve (u * x + v * y)) -
    (u * x + v * y) * rate (u * x + v * y)) * huv

theorem curve_strictMono : StrictMono curve := by
  intro x y h
  rw [← log_lt_log_iff (curve_pos _) (curve_pos _)]
  have hneg := mul_neg_of_neg_of_pos (sub_neg.mpr h) (rate_pos y)
  exact (support y x).trans_lt ((add_lt_add_right hneg _).trans_eq (add_zero _))

theorem curve_mono : Monotone curve := curve_strictMono.monotone

theorem P_mono : Monotone P := fun _ _ h => curve_mono (Nat.cast_le.mpr h)

theorem ratio_shift {y s w : ℝ} (hys : y ≤ s) (hw : 0 ≤ w) :
    curve s / curve (s - w) ≤ curve y / curve (y - w) := by
  rw [← log_le_log_iff (div_pos (curve_pos _) (curve_pos _))
    (div_pos (curve_pos _) (curve_pos _)), log_div (curve_pos _).ne' (curve_pos _).ne',
    log_div (curve_pos _).ne' (curve_pos _).ne']
  rcases le_total y (s - w) with h | h
  · have hr := mul_le_mul_of_nonneg_left (rate_antitone h) hw
    linarith only [support (s - w) s, support y (y - w), hr]
  · have hr := mul_le_mul_of_nonneg_left (rate_antitone h) (sub_nonneg.mpr hys)
    linarith only [support y s, support (s - w) (y - w), hr]

theorem rate_le_b {x : ℝ} (h : 205 ≤ x) : rate x ≤ log b := by
  refine (rate_antitone h).trans_eq ?_
  norm_num [rate]

theorem rate_le_c {x : ℝ} (h : 1158 ≤ x) : rate x ≤ log c := by
  rw [rate, ite_eq_right (not_lt_of_ge (le_trans (by norm_num) h)), ite_eq_right h.not_gt]
  exact last_le_c h

theorem rate_le_t (x : ℝ) : rate x ≤ log t := by
  by_cases h : x < 205
  · rw [rate, ite_eq_left h]
  · exact (rate_le_b (le_of_not_gt h)).trans log_b_le_t

theorem growth {r x y : ℝ} (hxy : x ≤ y) (hr : 0 < r) (hu : rate x ≤ log r) :
    curve y ≤ r ^ (y - x) * curve x := by
  rw [← log_le_log_iff (curve_pos _) (mul_pos (rpow_pos_of_pos hr _) (curve_pos _)),
    log_mul (rpow_pos_of_pos hr _).ne' (curve_pos _).ne', log_rpow hr, add_comm]
  exact (support x y).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hxy)))

theorem growth_t {x y : ℝ} (hxy : x ≤ y) : curve y ≤ t ^ (y - x) * curve x :=
  growth hxy t_pos (rate_le_t x)

theorem growth_b {x y : ℝ} (hx : 205 ≤ x) (hxy : x ≤ y) :
    curve y ≤ b ^ (y - x) * curve x := growth hxy b_pos (rate_le_b hx)

theorem growth_c {x y : ℝ} (hx : 1158 ≤ x) (hxy : x ≤ y) :
    curve y ≤ c ^ (y - x) * curve x := growth hxy c_pos (rate_le_c hx)

theorem P_growth {s d : ℕ} (hds : d ≤ s) : P s ≤ t ^ (s - d) * P d := by
  have h := growth_t (Nat.cast_le (α := ℝ) |>.mpr hds)
  rw [← Nat.cast_sub hds, rpow_natCast] at h
  exact h

theorem early_upper {s : ℕ} (hs : 4 ≤ s) : P s ≤ 13 / 5 * t ^ (s - 4) := by
  rw [mul_comm, ← P_four]
  exact P_growth hs

theorem P_first {s : ℕ} (hs : 4 ≤ s) (hs' : s ≤ 205) :
    P s = 13 / 5 * t ^ (s - 4) := by
  rw [P, curve_first (by exact_mod_cast hs'), ← rpow_natCast, Nat.cast_sub hs, Nat.cast_ofNat]

theorem P_middle {s : ℕ} (hs : 205 ≤ s) (hs' : s ≤ 1158) :
    P s = mid * b ^ (s - 205) := by
  rw [P, curve_middle (by exact_mod_cast hs) (by exact_mod_cast hs'),
    ← rpow_natCast, Nat.cast_sub hs, Nat.cast_ofNat]

end CollatzLocal.Five.Weight
end
