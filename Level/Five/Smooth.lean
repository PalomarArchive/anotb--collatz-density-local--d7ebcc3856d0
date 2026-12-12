module

public import Level.Five.SmoothGain
public import Level.Five.CapacityHarper
public import Level.Five.Harper
public import Level.Five.BlockRepair

/-!
# Entropy gain of a cyclic 166-bit interval

One four-letter block supplies the three-mark moves up to a carry
smaller than 2^170. Of the 2^233 additional noise positions, all but
a fraction 2^(-62) are common to every signed carry. The added entropy
of that noise is at most 2^(-60) when the original length is at least
2^293. All interval laws count indices, including repeated residues.
-/

@[expose] public section
namespace FourRoute
open Finset Real
open Route (P)

namespace Smooth

private theorem digit_neighbor (x : Fin (2 ^ 166)) :
    ∃ y : Fin (2 ^ 166), Hit 166 3 x.val y.val := by
  refine ⟨x, 0, Nat.zero_le _, 0, ?_, ?_⟩
  · refine ⟨fun _ => 0, ?_, ?_, ?_⟩ <;> simp
  · rw [sub_self, mul_zero]

private theorem digit_realized {n D : ℕ} (hD : 2 * 166 ≤ D)
    {z : ℤ} (hz : ¬ (3 : ℤ) ∣ z) (y : ℤ) :
    Realized (fun i j : Fin (2 ^ 166) => Hit 166 3 i.val j.val)
      (shifts n D z y) 1 (2 ^ 166) (2 ^ 170) := by
  obtain ⟨t₀, h₀, hrow⟩ := single_row_mod (n := n) (m := 166) hz y
    (show 166 + 164 < D by omega)
  refine ⟨t₀, h₀, ?_⟩
  intro i j hij
  obtain ⟨t, ht, c, hc, hsmall⟩ := hrow i.val j.val i.isLt j.isLt hij
  refine ⟨t, ht, c, ?_, ?_⟩
  · rw [nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_one, zsmul_eq_mul,
      mul_comm (c : ZMod (P n))]
    exact hc
  · exact_mod_cast hsmall

private theorem digit_size {n : ℕ} (hn : n ≤ 10 ^ 7) :
    log (Fintype.card (ZMod (P n))) ≤ 2 * 10 ^ 7 := by
  rw [ZMod.card, P, Nat.cast_pow, Nat.cast_ofNat, log_pow, mul_comm]
  have hlog : log 3 ≤ 2 := by
    linarith only [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
  have h : ((n - 1 : ℕ) : ℝ) ≤ 10 ^ 7 := by
    exact_mod_cast ((Nat.sub_le n 1).trans hn)
  exact mul_le_mul hlog h (Nat.cast_nonneg _) (by norm_num)

private theorem noise_ratio {M : ℕ} (hM : 2 ^ 293 ≤ M) :
    ((2 ^ 233 : ℕ) : ℝ) / M ≤ 1 / 2 ^ 60 := by
  have hm : 0 < M := lt_of_lt_of_le (by positivity) hM
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  have h : 2 ^ 233 * 2 ^ 60 ≤ M := by
    rw [← pow_add, show 233 + 60 = 293 by decide]
    exact hM
  exact_mod_cast h

end Smooth

/-- Before dividing by the expansion factor, the total error is bounded
by two to the power minus 37. -/
theorem cyclic_interval_gain_scaled {n D M : ℕ} (hn : n ≤ 10 ^ 7)
    (hD : 2 * 166 ≤ D) (hM : 2 ^ 293 ≤ M) {z : ℤ} (hz : ¬ (3 : ℤ) ∣ z)
    (y : ℤ) {p : ZMod (P n) → ℝ} (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1) :
    (12 / 125 : ℝ) * (ent (convolve (convolve p (interval (2 ^ 166) M)) (interval 1 (2 ^ 166))) -
      ent (convolve p (interval (2 ^ 166) M))) ≤ capacity (shifts n D z y) p + 1 / 2 ^ 37 := by
  have hl : 2 * 2 ^ 170 < (2 : ℕ) ^ 233 := by norm_num
  have hm : 0 < M := lt_of_lt_of_le (by positivity) hM
  have h := Smooth.cyclic_gain (by positivity : 0 < (2 : ℕ) ^ 166)
    Smooth.digit_neighbor harper166.expands (Smooth.digit_realized hD hz y) hl hm hp hs
  have hsize := Smooth.digit_size hn
  have hr := Smooth.noise_ratio hM
  push_cast at h hr
  linarith only [h, hsize, hr]

/-- The cyclic gain bound for every four-letter translation set in the sweep. -/
theorem cyclic_interval_gain {n D M : ℕ} (hn : n ≤ 10 ^ 7)
    (hD : 2 * 166 ≤ D) (hM : 2 ^ 293 ≤ M) {z : ℤ} (hz : ¬ (3 : ℤ) ∣ z)
    (y : ℤ) {p : ZMod (P n) → ℝ} (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1) :
    ent (convolve (convolve p (interval (2 ^ 166) M)) (interval 1 (2 ^ 166))) -
      ent (convolve p (interval (2 ^ 166) M)) ≤
      capacity (shifts n D z y) p / (12 / 125) + 1 / 10 ^ 9 := by
  linarith only [cyclic_interval_gain_scaled hn hD hM hz y hp hs]

end FourRoute
end
