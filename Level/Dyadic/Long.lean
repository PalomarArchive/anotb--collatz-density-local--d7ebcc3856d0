module

public import Level.Dyadic.Group
public import Level.Dyadic.Spread
public import Level.Dyadic.Phase
public import Level.Dyadic.LongPhase
import Mathlib.Data.ZMod.Units

/-!
# Discount for a long skip followed by a binary block

On the retained words the real rotation costs at most one hundred-thousandth
per phase. The binary frequency is a fixed unit times a power of three.
It can be averaged over the full skipped block because all terms in the
upper bound are nonnegative.
-/

@[expose] public section
namespace CollatzLocal.Binary
open Finset CollatzPosDens CollatzPosDens.Level.FixedTime

private theorem long_packet {s u h i : ℕ} {a : ℤ}
    (hb : 2 ^ (u + 1) * |a| ≤ (3 : ℤ) ^ s) (hu : 100 ≤ u)
    (hi : 8 * i ≤ 5 * (u - 100)) (hh' : h ≤ 21)
    (V : ZMod (2 ^ h)) (hV : V * 3 ^ s = 1) (j : ℕ) :
    ‖packet s h j (3^i * (a : ResidueGroup s))‖ ≤
      ‖band h j (V * (a : ZMod (2^h)) * 3^i)‖ + (part h j).card * (1/100000:ℝ) := by
  apply sub_le_iff_le_add'.mp
  refine (le_abs_self _).trans ((abs_norm_sub_norm_le _ _).trans ?_)
  rw [packet, band, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  rw [← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun w hw =>
    long_phase_retained hb hu hi hh' V hV w (mem_allWords.mp (mem_filter.mp hw).1)

private theorem long_weight {s u h i : ℕ} {a : ℤ}
    (hb : 2 ^ (u + 1) * |a| ≤ (3 : ℤ) ^ s) (hu : 100 ≤ u)
    (hi : 8 * i ≤ 5 * (u - 100)) (hh' : h ≤ 21)
    (V : ZMod (2 ^ h)) (hV : V * 3 ^ s = 1) :
    totalWeight s h (3^i * (a : ResidueGroup s)) ≤
      (∑ j ∈ range (h+1), ‖band h j (V * (a : ZMod (2^h)) * 3^i)‖) +
        2^h * (1/100000:ℝ) := by
  have hm : (allWords h : Set BWord).MapsTo ones (range (h+1)) := by
    intro w hw
    exact mem_range.mpr (Nat.lt_succ_of_le ((ones_le_length w).trans_eq (mem_allWords.mp hw)))
  have hc : ∑ j ∈ range (h+1), (part h j).card = 2^h :=
    (card_eq_sum_card_fiberwise hm).symm.trans (card_allWords h)
  unfold totalWeight
  refine (sum_le_sum fun j _ => long_packet hb hu hi hh' V hV j).trans_eq ?_
  rw [sum_add_distrib, ← sum_mul, ← Nat.cast_sum, hc, Nat.cast_pow, Nat.cast_ofNat]

/-- The sum over the retained skip words is taken with its original mass. -/
theorem long_discount {s u h v : ℕ} {a : ℤ} {ε : ℝ}
    (ha : Odd a) (hb : 2 ^ (u + 1) * |a| ≤ (3 : ℤ) ^ s) (hu : 100 ≤ u)
    (hv : 8 * v ≤ 5 * (u - 100)) (hh : 3 ≤ h) (hh' : h ≤ 21) (hp : (2 ^ (h - 2)) ^ 2 ≤ u)
    (hε : 0 ≤ ε) (hnum : 2 * ((h : ℝ) + 1) ≤ ε ^ 2 * 2 ^ h) :
    ∑ w ∈ (allWords u).filter (fun w => ones w ≤ v),
      totalWeight s h (3^(ones w) * (a : ResidueGroup s)) ≤
        (ε+1/100000)*((2:ℝ)^u*2^h) := by
  let V : ZMod (2^h) := (3^s : ZMod (2^h))⁻¹
  have h₃ : IsUnit (3 : ZMod (2^h)) := by
    simpa only [Nat.cast_ofNat] using (ZMod.isUnit_iff_coprime 3 (2^h)).mpr
      ((show Nat.Coprime 3 2 by decide).pow_right h)
  have hV : V * 3^s = 1 := ZMod.inv_mul_of_unit _ (h₃.pow s)
  have hau : IsUnit (a : ZMod (2^h)) := by
    rw [ZMod.coe_int_isUnit_iff_isCoprime, Nat.cast_pow, Nat.cast_ofNat]
    exact ha.isCoprime_two.symm.pow_left
  have hunit : IsUnit (V * (a : ZMod (2^h))) := (IsUnit.of_mul_eq_one _ hV).mul hau
  let F (w : BWord) := ∑ j ∈ range (h+1), ‖band h j (V * (a : ZMod (2^h)) * 3^(ones w))‖
  have hs : ∑ w ∈ allWords u, F w ≤ ε * ((2:ℝ)^u * 2^h) :=
    spread_small hh (by positivity) hp _ hunit le_rfl ε hε hnum
  calc _ ≤ ∑ w ∈ (allWords u).filter (fun w => ones w ≤ v), (F w + 2^h * (1/100000:ℝ)) := by
          refine sum_le_sum fun w hw => ?_
          have hwv := (mem_filter.mp hw).2
          exact long_weight hb hu (by omega : 8*ones w ≤ 5*(u-100)) hh' V hV
    _ ≤ ∑ w ∈ allWords u, (F w + 2^h * (1/100000:ℝ)) := by
      refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun w _ _ => ?_
      exact add_nonneg (sum_nonneg fun _ _ => norm_nonneg _) (by positivity)
    _ = (∑ w ∈ allWords u, F w) + (2:ℝ)^u * (2^h * (1/100000:ℝ)) := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, card_allWords, Nat.cast_pow, Nat.cast_ofNat]
    _ ≤ _ := by linarith only [hs]

end CollatzLocal.Binary
end
