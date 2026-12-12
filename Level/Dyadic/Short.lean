module

public import Level.Dyadic.Group
public import Level.Dyadic.Bin
public import Level.Dyadic.Phase

/-!
# Averaged discount from a two-bit cut

The two words of weight one have numerators one and two. Removing their
common phase leaves a single quarter rotation. For at least half the
skipped words, the odd numerator of that rotation remains centered.
-/

@[expose] public section
namespace CollatzLocal.Binary
open Finset CollatzPosDens CollatzPosDens.Level.FixedTime

/-- Only the two mixed words can cancel in a two-bit cut. -/
theorem short_total (s : ℕ) (y : ResidueGroup s) :
    totalWeight s 2 y = 2 + ‖1 + fxChar s (-(y * (2⁻¹) ^ 2))‖ := by
  have h0 : part 2 0 = {[false, false]} := by decide
  have h1 : part 2 1 = {[false, true], [true, false]} := by decide
  have h2 : part 2 2 = {[true, true]} := by decide
  have hp0 : ‖packet s 2 0 y‖ = 1 := by
    rw [packet, h0, sum_singleton, AddChar.norm_apply]
  have hp2 : ‖packet s 2 2 y‖ = 1 := by
    rw [packet, h2, sum_singleton, AddChar.norm_apply]
  have hp1 : packet s 2 1 y =
      fxChar s (-(y * (2⁻¹) ^ 2)) * (1 + fxChar s (-(y * (2⁻¹) ^ 2))) := by
    rw [packet, h1, sum_insert (by decide), sum_singleton,
      show num [false, true] = 1 by decide, show num [true, false] = 2 by decide,
      Nat.cast_one, Nat.cast_ofNat, _root_.mul_one, _root_.mul_add, _root_.mul_one,
      ← AddChar.map_add_eq_mul]
    congr 2
    ring
  rw [totalWeight, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_zero,
    hp0, hp1, hp2, norm_mul, AddChar.norm_apply]
  ring

private theorem short_low {s u j : ℕ} {a : ℤ} (ha : Odd a)
    (hb : 2 ^ (u + 1) * |a| ≤ (3 : ℤ) ^ s) (hj : 2 * j ≤ u) :
    totalWeight s 2 (3 ^ j * (a : ResidueGroup s)) ≤ 3.848 := by
  have h3 : (3 : ℤ) ^ j ≤ 2 ^ u := by
    calc
      _ ≤ ((2 : ℤ) ^ 2) ^ j := pow_le_pow_left₀ (by norm_num) (by norm_num) j
      _ = 2 ^ (2 * j) := (pow_mul 2 2 j).symm
      _ ≤ 2 ^ u := pow_le_pow_right₀ (by norm_num) hj
  have hbb : 2 * |-(3 ^ j * a)| ≤ (3 : ℤ) ^ s := by
    rw [abs_neg, abs_mul, abs_of_pos (by positivity : 0 < (3 : ℤ) ^ j), ← _root_.mul_assoc]
    rw [pow_succ' 2 u] at hb
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (by norm_num))
      (abs_nonneg _)).trans hb
  have ho : Odd (-(3 ^ j * a)) := ((show Odd (3 : ℤ) from ⟨1, rfl⟩).pow.mul ha).neg
  have hp := short_phase s _ ho hbb
  rw [Int.cast_neg, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, _root_.neg_mul] at hp
  rw [short_total]
  linarith

/-- Averaging over the skip saves at least 1.9 percent of the two-bit mass. -/
theorem short_discount {s u : ℕ} {a : ℤ} (ha : Odd a)
    (hb : 2 ^ (u + 1) * |a| ≤ (3 : ℤ) ^ s) :
    (∑ w ∈ allWords u, totalWeight s 2 (3 ^ (ones w) * (a : ResidueGroup s))) ≤
      0.981 * ((2 : ℝ) ^ u * 2 ^ 2) := by
  have hw (w : BWord) :
      totalWeight s 2 (3 ^ (ones w) * (a : ResidueGroup s)) ≤
        4 - (if 2 * ones w ≤ u then 0.152 else 0) := by
    split
    · next hj => linarith only [short_low ha hb hj]
    · rw [short_total]
      have hnorm (y : ResidueGroup s) : ‖1 + fxChar s y‖ ≤ 2 := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_one, AddChar.norm_apply]
        norm_num
      linarith only [hnorm (-(3 ^ ones w * (a : ResidueGroup s) * (2⁻¹) ^ 2))]
  refine (sum_le_sum (s := allWords u) (fun w _ => hw w)).trans ?_
  rw [sum_sub_distrib, sum_const, ← sum_filter, sum_const, nsmul_eq_mul, nsmul_eq_mul,
    card_allWords, Nat.cast_pow, Nat.cast_ofNat]
  have hhalf : (2 : ℝ) ^ u ≤ 2 * #{w ∈ allWords u | 2 * ones w ≤ u} := by
    exact_mod_cast bin_half u
  linarith only [hhalf]

end CollatzLocal.Binary
end
