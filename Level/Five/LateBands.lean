module

public import Level.Five.LateBandsSum
public import Level.Five.LateBandsCost
public import Level.Five.HeadBound
public import Level.Five.CompareBits

/-!
# Late smoothing of complete binary laws

For every finite upper projection the same two prices apply, independently
of the number of bands. Squared energy is added by orthogonality. Each
omitted head costs its fair mass twice, once for each projection.
-/

@[expose] public section

namespace CollatzLocal.Five.LateBands

open CollatzPosDens CollatzPosDens.Level.FixedTime LatePrices

variable {j m n k Q B D : ℕ}

theorem length_bound (hnQ : n ≤ Q) (hQ : (Q : ℝ) ≤ 0.1275 * lateLength j) :
    (n : ℝ) ≤ lateLength j := by
  refine (Nat.cast_le.mpr hnQ).trans (hQ.trans ?_)
  exact mul_le_of_le_one_left (Nat.cast_nonneg _) (by norm_num)

theorem loss_price (hm : 2 ^ 20 ≤ m) (hmn : m < n) :
    2 * (3 / (n : ℝ) ^ 2) ≤ 6 / (m : ℝ) ^ 2 := by
  have hm0 : 0 < m := by omega
  rw [← mul_div_assoc, show (2 : ℝ) * 3 = 6 by norm_num]
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr hmn.le) 2)

theorem bits_band (hm : 2 ^ 20 ≤ m) (hmn : m < n) (hr : 25 * n ≤ 26 * m)
    (hs : (n : ℝ) ≤ lateLength j) (hnD : n ≤ D) (hHB : headLen n ≤ B) (hB : B ≤ D) :
    BandBound m n (bits D B) (0.14 * g j m ^ 2) (6 / (m : ℝ) ^ 2) := by
  have he := (groupMass_extend_energy hmn hnD (kept_subset n) (kept_count n)
    (count_depth hm hmn hr) hHB hB).trans (energy hm hmn hr hs)
  exact (band_of_head hmn.le (kept_subset n) hHB hB (kept_loss (hm.trans hmn.le)) he).mono
    le_rfl (loss_price hm hmn)

/-- Only the logarithmic factor needs the upper precision bounded by the length. -/
theorem bits_bound_of_le (hk : 2 ^ 20 ≤ k) (hkQ : k ≤ Q) (hQ : Q ≤ lateLength j)
    (hB : B ≤ D) (hD : Q ≤ D) (hfit : 1585 * Q ≤ 1000 * B) :
    BandBound k Q (bits D B) (g j k ^ 2) (h k) := by
  have hstep : ∀ m n, k ≤ m → m < n → n ≤ Q → 25 * n ≤ 26 * m →
      BandBound m n (bits D B) (0.14 * (1 * g j m) ^ 2) (1 * (6 / (m : ℝ) ^ 2)) := by
    intro m n hkm hmn hnQ hr
    simp only [one_mul]
    exact bits_band (hk.trans hkm) hmn hr (Nat.cast_le.mpr (hnQ.trans hQ)) (hnQ.trans hD)
      (headLen_le (by omega)) hB
  simpa only [one_mul] using combine (j := j) (A := 1) (C := 1) hk hkQ (by norm_num) hstep

/-- The smoothing bound (B), uniform over all fitting upper projections. -/
theorem bits_bound (hk : 2 ^ 20 ≤ k) (hkQ : k ≤ Q) (hQ : (Q : ℝ) ≤ 0.1275 * lateLength j)
    (hB : B ≤ D) (hD : Q ≤ D) (hfit : 1585 * Q ≤ 1000 * B) :
    BandBound k Q (bits D B) (g j k ^ 2) (h k) :=
  bits_bound_of_le hk hkQ (Nat.cast_le.mp (length_bound le_rfl hQ)) hB hD hfit

end CollatzLocal.Five.LateBands
end
