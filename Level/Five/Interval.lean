module

public import Level.Five.IntervalCyclic
public import Level.Five.TelescopeDefs
import Level.Five.ScaleBasic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Endpoints and rounding for the auxiliary entropy gain

The initial interval costs less than 208. Rounding its evolving length
to a multiple of 81 and dropping the first digit loses at most 10⁻¹¹.
At the stopping time the same tolerance recovers the entropy deficit.
-/

@[expose] public section

namespace FourRoute.Sweep
open Finset Real
open Route (P)

variable {n M : ℕ} {p : ZMod (P n) → ℝ}

theorem noise_start (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1) :
    noise p (2 ^ 300) ≤ 208 := by
  unfold noise
  refine (ent_convolve_interval_le hp hs _ (by positivity)).trans ?_
  rw [Nat.cast_pow, Nat.cast_ofNat, log_pow, Nat.cast_ofNat]
  linarith only [log_two_lt_d9]

theorem noise_quotient_lower (hM : 2 ^ 300 ≤ M) : 2 ^ 293 ≤ M / 81 := by omega

theorem noise_round (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1)
    (hM : 2 ^ 300 ≤ M) :
    noise p (81 * (M / 81)) ≤ noise p M + 1 / 10 ^ 11 := by
  unfold noise
  linarith only [ent_convolve_interval_round hp hs ((2 : ZMod (P n)) ^ 166)⁻¹ hM]

theorem noise_round_drop (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1)
    (hM : 2 ^ 300 ≤ M) :
    ent (convolve p (interval (81 • ((2 : ZMod (P n)) ^ 166)⁻¹) (M / 81))) -
      ent p ≤ noise p M + 1 / 10 ^ 11 := by
  unfold noise
  linarith only [ent_convolve_interval_round_drop hp hs ((2 : ZMod (P n)) ^ 166)⁻¹ hM]

theorem noise_le_deficit (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1) (hM : 0 < M) :
    noise p M ≤ log (P n) - ent p := by
  let B := ((2 : ZMod (P n)) ^ 166)⁻¹
  have ht : ∑ y, convolve p (interval B M) y = 1 := by
    rw [sum_convolve, sum_interval B hM, hs, one_mul]
  have h := ent_le_log_card _ (convolve_nonneg hp (interval_nonneg B M)) ht
  rw [ZMod.card] at h
  exact sub_le_sub h le_rfl

theorem noise_terminal_of_P (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1)
    (hM : 2 ^ 290 * P n ≤ M) :
    log (P n) - ent p - 1 / 10 ^ 11 ≤ noise p M := by
  have hu := (two_unit n).pow 166
  have hB : IsUnit (((2 : ZMod (P n)) ^ 166)⁻¹) :=
    ⟨⟨_, _, ZMod.inv_mul_of_unit _ hu, ZMod.mul_inv_of_unit _ hu⟩, rfl⟩
  unfold noise
  linarith only [ent_convolve_interval_zmod hp hs hB hM]

/-- The stronger stopping condition used by the sweep budget. -/
theorem noise_terminal (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1)
    (hM : 2 ^ 290 * 3 ^ n ≤ M) :
    log (P n) - ent p - 0.000000001 ≤ noise p M := by
  have h : 2 ^ 290 * P n ≤ M :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 3) (Nat.sub_le n 1))).trans hM
  linarith only [noise_terminal_of_P hp hs h]

end FourRoute.Sweep
end
