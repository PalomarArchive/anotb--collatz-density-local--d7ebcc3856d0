module

public import Level.Five.TelescopeDefs
public import Level.Five.ScaleBasic
public import Level.Five.IntervalProduct

/-!
# Successive interval lengths

Rescale both the law and its independent noise by the same power of
two. In these coordinates, increasing the length by a factor of 2^166
adds a uniform low digit while retaining the preceding high digit.
-/

@[expose] public section
namespace FourRoute.Sweep
open Finset
open Route (P)

variable {n : ℕ}

/-- Scaling the sum sends the interval step to the same multiple. -/
theorem scaled_convolve_interval (p : ZMod (P n) → ℝ) (D : ℕ)
    (b : ZMod (P n)) (M : ℕ) :
    scaled n D (convolve p (interval b M)) =
      convolve (scaled n D p) (interval (2 ^ D * b) M) := by
  funext x
  obtain ⟨y, rfl⟩ := (scaleEquiv n D).surjective x
  rw [scaleEquiv_apply, scaled_mul, convolve_interval, convolve_interval]
  refine congrArg ((M : ℝ)⁻¹ * ·) (sum_congr rfl fun i _ => ?_)
  rw [nsmul_eq_mul, nsmul_eq_mul, mul_left_comm (i : ZMod (P n)), ← mul_sub, scaled_mul]

theorem ent_scaled_interval (p : ZMod (P n) → ℝ) (D : ℕ)
    (b : ZMod (P n)) (M : ℕ) :
    ent (convolve (scaled n D p) (interval (2 ^ D * b) M)) =
      ent (convolve p (interval b M)) := by
  rw [← scaled_convolve_interval, ent_scaled]

/-- In units of the low digit, the noise has step one. -/
theorem noise_eq_interval (p : ZMod (P n) → ℝ) (M : ℕ) :
    noise p M = ent (convolve (scaled n 166 p) (interval 1 M)) - ent p := by
  have h := ent_scaled_interval p 166 ((2 : ZMod (P n)) ^ 166)⁻¹ M
  rw [ZMod.mul_inv_of_unit _ ((two_unit n).pow 166)] at h
  rw [noise, h]

/-- The next independent low digit gives exactly the increment estimated in (8). -/
theorem noise_step_eq (p : ZMod (P n) → ℝ) (M : ℕ) :
    noise (scaled n 166 p) (2 ^ 166 * M) - noise p M =
      ent (convolve (convolve (scaled n (166 + 166) p) (interval (2 ^ 166) M))
        (interval 1 (2 ^ 166))) -
      ent (convolve (scaled n (166 + 166) p) (interval (2 ^ 166) M)) := by
  have h := ent_scaled_interval (scaled n 166 p) 166 1 M
  rw [mul_one] at h
  rw [noise_eq_interval, noise_eq_interval, ent_scaled, sub_sub_sub_cancel_right,
    convolve_interval_mul_swap, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_one,
    ← h, scaled_scaled]

/-- Independent interval noise gains less entropy at a maximizing output. -/
theorem noise_optimal {T : Finset (ZMod (P n))} (hT : T.Nonempty)
    {p q : ZMod (P n) → ℝ} {A : ZMod (P n) → ZMod (P n) → ℝ}
    (h : Transport (fun x y => y - x ∈ T) p q A)
    (ho : EntOptimal (fun x y => y - x ∈ T) p q)
    {M : ℕ} (hM : 0 < M) : noise q M ≤ noise p M :=
  ent_convolve_sub_le hT h ho (interval_nonneg _ _) (sum_interval _ hM)

end FourRoute.Sweep
end
