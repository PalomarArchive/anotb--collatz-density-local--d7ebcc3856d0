module

public import Level.Five.LongSkipPrice
public import Level.Five.PrefixCrest
public import Level.Five.PrefixWeightPeak

/-!
# Exclusion of long skips at a marked maximum

The threshold leaves at least four digits on every retained path.
The other counts can exhaust the depth and are charged individually
before the oscillatory estimate is applied.
-/

@[expose] public section

namespace CollatzLocal.Five.LongSkip

open CollatzPosDens

def keep (u : ℕ) : Set ℕ := {j | (j : ℝ) ≤ 0.545 * u}

private theorem depth_le {u s : ℕ} (hy : 200 * (u + 1) < 317 * s) :
    (u : ℝ) / 1.585 ≤ s := by
  rw [scale_eq, div_le_iff₀ (by norm_num), mul_comm (s : ℝ)]
  exact_mod_cast (show 200 * u ≤ 317 * s by omega)

theorem left {u s j : ℕ} (hu : 6000 ≤ u) (hy : 200 * (u + 1) < 317 * s)
    (hj : j ∈ keep u) : 4 ≤ s - j := by
  have hu' : (6000 : ℝ) ≤ u := by exact_mod_cast hu
  have hs := depth_le hy
  rw [scale_eq] at hs
  change (j : ℝ) ≤ 0.545 * u at hj
  have hd : (4 : ℝ) + j ≤ s := by linarith only [hu', hs, hj]
  have : 4 + j ≤ s := by exact_mod_cast hd
  omega

variable {s u : ℕ} {x : ResidueGroup s} {f : ℕ → ℂ} {a : ℤ}

/-- A putative maximizing coefficient has normalized magnitude strictly below one. -/
theorem dft_lt (hp : Marked.Peak Weight.P s x f) (hu : 6000 ≤ u)
    (hy : 200 * (u + 1) < 317 * s) (hx : x = 2 ^ u * (a : ResidueGroup s))
    (ha : Odd a) (hb : 2 ^ (u + 1) * |a| ≤ (3 : ℤ) ^ s) :
    Weight.P s / (Weight.P s * ‖Marked.dft s x f‖) * ‖Marked.dft s x f‖ < 1 := by
  have hT (j : ℕ) (_ : j ≤ k u + M u) (hj : j ∈ keep u) : j < s := by
    have := left hu hy hj
    omega
  have hP := div_nonneg (Weight.P_pos s).le (zero_lt_one.trans hp.above).le
  refine lt_of_le_of_lt (Marked.block_constant (r := r u) (length u) (M_min hu) (r_min u)
    (period hu) (r_gap hu) hx ha hb hp.bounded hP hT (off u)
    (fun j _ => off_nonneg u j) ?_ (c_pos u).le ?_) (price hu)
  · intro j _ hj
    have hhi : 0.545 * (u : ℝ) < j := lt_of_not_ge hj
    rw [off, ite_eq_left hhi]
    exact Weight.peak_raw hp _ _
  · intro j _ hj
    exact Weight.peak_retained hp (depth_le hy) _ (show (j : ℝ) ≤ 0.545 * u from hj)
      (left hu hy hj)

/-- No first failure can have a centered skip of 6000 bits or more. -/
theorem no_peak (hp : Marked.Peak Weight.P s x f) (hu : 6000 ≤ u)
    (hy : 200 * (u + 1) < 317 * s) (hx : x = 2 ^ u * (a : ResidueGroup s))
    (ha : Odd a) (hb : 2 ^ (u + 1) * |a| ≤ (3 : ℤ) ^ s) : False :=
  (dft_lt hp hu hy hx ha hb).ne hp.normalized

end CollatzLocal.Five.LongSkip
end
