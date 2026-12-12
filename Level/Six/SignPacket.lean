module

public import Level.Dyadic.Group
public import Level.Six.Sign
public import Level.Six.Angle

/-!
# Packet weights from the sign of the last bit

The initial power of two cancels all but one modular division in the
second block. We retain cancellation within each count class and charge
the phase errors individually before summing over the skipped words.
-/

@[expose] public section
namespace CollatzLocal.Binary
open Finset CollatzPosDens CollatzPosDens.Level.FixedTime

private theorem packet_half {s m : ℕ} (hm : 1 ≤ m) (i j : ℕ) (a : ResidueGroup s) :
    packet s m j (3 ^ i * (2 ^ (m - 1) * a)) =
      ∑ v ∈ part m j, fxChar s (-(3 ^ i * a * (num v : ResidueGroup s) * 2⁻¹)) := by
  have hc : (2 : ResidueGroup s) ^ (m - 1) * 2⁻¹ ^ m = 2⁻¹ := by
    rw [show ((2 : ResidueGroup s)⁻¹) ^ m = 2⁻¹ ^ (m - 1) * 2⁻¹ by
      rw [← pow_succ, Nat.sub_add_cancel hm], ← mul_assoc, two_pow_mul_inv_two_pow, one_mul]
  unfold packet
  refine sum_congr rfl fun v _ => ?_
  apply congrArg (fun z => fxChar s (-z))
  calc
    _ = 3 ^ i * a * (num v : ResidueGroup s) * (2 ^ (m - 1) * 2⁻¹ ^ m) := by ring
    _ = _ := by rw [hc]

private theorem sign_weight {s m : ℕ} (hm : 1 ≤ m) (i : ℕ) (a : ResidueGroup s) :
    totalWeight s m (3 ^ i * (2 ^ (m - 1) * a)) ≤ lastWeight m +
      ∑ v ∈ allWords m, ‖fxChar s (-(3 ^ i * a * (num v : ResidueGroup s) * 2⁻¹)) -
        (-1 : ℂ) ^ num v‖ := by
  have hmap : ∀ v ∈ allWords m, ones v ∈ range (m + 1) := by
    intro v hv
    exact mem_range.mpr (Nat.lt_succ_of_le ((ones_le_length v).trans_eq (mem_allWords.mp hv)))
  rw [totalWeight, lastWeight, ← sum_fiberwise_of_maps_to hmap, ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  apply sub_le_iff_le_add'.mp
  refine (le_abs_self _).trans ((abs_norm_sub_norm_le _ _).trans ?_)
  rw [packet_half hm, ← sum_sub_distrib]
  exact norm_sum_le _ _

private theorem sign_packet_bound {s k m : ℕ} (hm : 1 ≤ m) {a : ℤ} (ha : Odd a)
    (hb : 2 ^ (k + m) * |a| ≤ (3 : ℤ) ^ s) {c : ℝ}
    (hc : lastWeight m ≤ c * (2 : ℝ) ^ m / Real.sqrt m) :
    ∑ w ∈ allWords k, totalWeight s m (3 ^ (ones w) * (2 ^ (m - 1) * (a : ResidueGroup s))) ≤
      (c / Real.sqrt m + 2 * Real.sqrt m * 0.966 ^ k) * ((2 : ℝ) ^ k * 2 ^ m) := by
  refine (sum_le_sum (s := allWords k)
    fun w _ => sign_weight hm (ones w) (a : ResidueGroup s)).trans ?_
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, card_allWords, Nat.cast_pow, Nat.cast_ofNat]
  refine (add_le_add (mul_le_mul_of_nonneg_left hc (by positivity : (0 : ℝ) ≤ 2 ^ k))
    (angle_error hm ha hb)).trans_eq ?_
  ring

/-- The average packet weight after a skip, with the sign error included. -/
theorem sign_packet {s k m : ℕ} (hm : 1 ≤ m) {a : ℤ} (ha : Odd a)
    (hb : 2 ^ (k + m) * |a| ≤ (3 : ℤ) ^ s) :
    ∑ w ∈ allWords k, totalWeight s m (3 ^ (ones w) * (2 ^ (m - 1) * (a : ResidueGroup s))) ≤
      (1 / Real.sqrt m + 2 * Real.sqrt m * 0.966 ^ k) * ((2 : ℝ) ^ k * 2 ^ m) :=
  sign_packet_bound hm ha hb (by simpa only [one_mul] using lastWeight_le hm)

/-- The sharper central coefficient estimate applies from 64 bits onward. -/
theorem sign_packet_81 {s k m : ℕ} (hm : 64 ≤ m) {a : ℤ} (ha : Odd a)
    (hb : 2 ^ (k + m) * |a| ≤ (3 : ℤ) ^ s) :
    ∑ w ∈ allWords k, totalWeight s m (3 ^ (ones w) * (2 ^ (m - 1) * (a : ResidueGroup s))) ≤
      (0.81 / Real.sqrt m + 2 * Real.sqrt m * 0.966 ^ k) * ((2 : ℝ) ^ k * 2 ^ m) :=
  sign_packet_bound (by omega) ha hb (lastWeight_le_81 hm)

end CollatzLocal.Binary
end
