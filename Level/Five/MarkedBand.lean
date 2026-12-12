module

public import Level.Five.MarkedBandEnergy
public import Level.Five.LateBandsSum
public import Level.Five.LateBandsCost

/-!
# The high part of the two count-moment tests

At each conductor, average any remaining bits with the marker in
place. Its absolute bound scales both the retained norm and the
discarded mass. Orthogonality then pays the same bound on the union
of all bands.
-/

@[expose] public section
namespace CollatzLocal.Five

open CollatzPosDens LateBands

variable {j k Q B D : ℕ} {F : ℕ → ℝ} {C : ℝ}

/-- A signed marker with any positive uniform bound. Only the upper
precision itself, not the ambient depth, must fit the length scale. -/
theorem markedBits_bandBound_of_abs (hk : 2 ^ 20 ≤ k) (hkQ : k ≤ Q)
    (hQS : (Q : ℝ) ≤ lateLength j) (hQD : Q ≤ D) (hBD : B ≤ D)
    (hfit : 1585 * Q ≤ 1000 * B) (hC : 0 < C) (hF : ∀ d, |F d| ≤ C) :
    BandBound k Q (markedBits D B F) ((C * LatePrices.g j k) ^ 2) (C * LatePrices.h k) := by
  refine LateBands.combine hk hkQ hC.le ?_
  intro m n hkm hmn hnQ hr
  have hm := hk.trans hkm
  have hn := hm.trans hmn.le
  have hs : (n : ℝ) ≤ lateLength j := (Nat.cast_le.mpr hnQ).trans hQS
  have hb := headLen_le (show 1585 * n ≤ 1000 * B by omega)
  have he := (MarkedBand.energy hmn (hnQ.trans hQD) (kept_subset n) (kept_count n)
    (count_depth hm hmn hr) hb hBD hC hF).trans (energy_scaled C hm hmn hr hs)
  have hl := (MarkedBand.omitted (kept_subset n) hb hBD hF).trans
    (mul_le_mul_of_nonneg_left (kept_loss hn) hC.le)
  refine (BandBound.of_detail hmn.le _ _ he hl).mono le_rfl ?_
  have hm0 : 0 < m := by omega
  calc
    _ = C * (6 / (n : ℝ) ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hmn.le) 2)) hC.le

/-- Full-horizon markers in the range of the two clipped moments. -/
theorem markedBits_bandBound (hk : 2 ^ 20 ≤ k) (hkQ : k ≤ Q)
    (hQS : 10000 * Q ≤ 1275 * lateLength j) (hQD : Q ≤ D) (hBD : B ≤ D)
    (hfit : 1585 * Q ≤ 1000 * B) (hF : ∀ d, 0 ≤ F d ∧ F d ≤ 7) :
    BandBound k Q (markedBits D B F) ((7 * LatePrices.g j k) ^ 2) (7 * LatePrices.h k) := by
  refine markedBits_bandBound_of_abs hk hkQ (Nat.cast_le.mpr (by omega)) hQD hBD hfit
    (by norm_num) fun d => ?_
  rw [abs_of_nonneg (hF d).1]
  exact (hF d).2

end CollatzLocal.Five
end
