module

public import Level.Five.ScaleBasic

/-!
# Capacity bounds at a fixed input prefix

Row support bounds the gain by the logarithm of the number of possible
words. For monotonicity, lengthening the duration by an even amount
dilates the input and applies the same dilation plus a constant to the
output. Both maps preserve entropy.
-/

@[expose] public section
namespace FourRoute.Sweep

open Real
open Route (P)

variable {n i j : ℕ} {z : ℤ} {p : ZMod (P n) → ℝ}

theorem cap_nonneg (hz : ¬ (3 : ℤ) ∣ z) (hp : ∀ x, 0 ≤ p x) (hi : 2 ≤ i) :
    0 ≤ cap n z p i :=
  capacity_nonneg (cap_nonempty n hz hi) (scaled_nonneg _ hp)

theorem cap_le (hz : ¬ (3 : ℤ) ∣ z) (hp : ∀ x, 0 ≤ p x)
    (hs : ∑ x, p x = 1) (hi : 2 ≤ i) :
    cap n z p i ≤ 4 * Real.log ((i : ℝ) * 166) := by
  have hn := cap_nonempty n hz hi
  have ht := capacity_le_log_card hn (scaled_nonneg (i * 166) hp) ((sum_scaled n _ p).trans hs)
  have hpos : (0 : ℝ) < (shifts n (i * 166) z 1).card := by exact_mod_cast hn.card_pos
  have hcard : ((shifts n (i * 166) z 1).card : ℝ) ≤ ((i : ℝ) * 166) ^ 4 := by
    exact_mod_cast card_shifts_le n (i * 166) z 1
  refine ht.trans ((log_le_log hpos hcard).trans_eq ?_)
  norm_num [log_pow]

/-- Extending all slots by an even duration preserves every admissible
joint law after separate relabelings of the input and output. -/
theorem capacity_extend {D h : ℕ} (hz : ¬ (3 : ℤ) ∣ z) (y : ℤ)
    (hp : ∀ x, 0 ≤ p x) (hD : 18 ≤ D) (hh : Even h) :
    capacity (shifts n D z y) (scaled n D p) ≤
      capacity (shifts n (D + h) z y) (scaled n (D + h) p) := by
  obtain ⟨b, hb⟩ := shifts_mono n D h z y hh
  let e := scaleEquiv n h
  let f := e.trans (Equiv.addRight b)
  have hm (x y' : ZMod (P n)) (ht : f.symm y' - e.symm x ∈ shifts n D z y) :
      y' - x ∈ shifts n (D + h) z y := by
    obtain ⟨u, rfl⟩ := e.surjective x
    obtain ⟨v, rfl⟩ := f.surjective y'
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at ht
    change 2 ^ h * v + b - 2 ^ h * u ∈ shifts n (D + h) z y
    rw [add_sub_right_comm, ← mul_sub]
    exact hb _ ht
  rw [← scaled_scaled]
  exact capacity_reindex_le (shifts_nonempty n hD hz y)
    (shifts_nonempty n (by omega) hz y) (scaled_nonneg _ hp) e.symm f.symm hm

theorem cap_mono (hz : ¬ (3 : ℤ) ∣ z) (hp : ∀ x, 0 ≤ p x) (hi : 2 ≤ i) (hij : i ≤ j) :
    cap n z p i ≤ cap n z p j := by
  have hh : Even ((j - i) * 166) := ⟨(j - i) * 83, by omega⟩
  unfold cap
  rw [show j * 166 = i * 166 + (j - i) * 166 by omega]
  exact capacity_extend hz 1 hp (by omega) hh

end FourRoute.Sweep
end
