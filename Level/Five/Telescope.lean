module

public import Level.Five.TelescopeStep
import Level.Five.Smooth

/-!
# Interval entropy after a single optimal block

Fix one prefix z and a conditional law p. At the kth interpolation
point the input is multiplied by 2^(166k) and the interval length by the
same factor. Each increment costs the capacity at index k+2, so that the
telescope from 0 to j uses exactly the indices from 2 through j+1.
-/

@[expose] public section
namespace FourRoute.Sweep
open Finset
open Route (P)

variable {n j L : ℕ} {z : ℤ} {p q : ZMod (P n) → ℝ}

/-- One new digit is bounded by smoothing at the rescaled input. -/
theorem noise_increment (hn : n ≤ 10 ^ 7) (hz : ¬ (3 : ℤ) ∣ z)
    (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1) (hL : 2 ^ 293 ≤ L) (k : ℕ) :
    noise (scaled n ((k + 1) * 166) p) (2 ^ ((k + 1) * 166) * L) -
      noise (scaled n (k * 166) p) (2 ^ (k * 166) * L) ≤
        125 / 12 * cap n z p (k + 2) + 1 / 10 ^ 9 := by
  have hM : 2 ^ 293 ≤ 2 ^ (k * 166) * L :=
    hL.trans (Nat.le_mul_of_pos_left L (by positivity))
  have hD : 2 * 166 ≤ (k + 2) * 166 := by omega
  have h := cyclic_interval_gain hn hD hM hz 1 (scaled_nonneg _ hp)
    ((sum_scaled n ((k + 2) * 166) p).trans hs)
  have he : 2 ^ ((k + 1) * 166) * L = 2 ^ 166 * (2 ^ (k * 166) * L) := by
    rw [Nat.succ_mul, pow_add, mul_comm _ (2 ^ 166), mul_assoc]
  rw [he, Nat.succ_mul, ← scaled_scaled, noise_step_eq, scaled_scaled,
    show k * 166 + (166 + 166) = (k + 2) * 166 by omega, cap]
  linarith only [h]

/-- The estimate before the final transition, with the exact number of errors. -/
theorem noise_scaled_le (hn : n ≤ 10 ^ 7) (hz : ¬ (3 : ℤ) ∣ z)
    (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1) (hL : 2 ^ 293 ≤ L) (j : ℕ) :
    noise (scaled n (j * 166) p) (2 ^ (j * 166) * L) ≤
      noise p L + 125 / 12 * (∑ i ∈ Icc 2 (j + 1), cap n z p i) + j * (1 / 10 ^ 9) := by
  induction j with
  | zero =>
    have he : scaled n 0 p = p := by
      funext x
      simpa only [pow_zero, one_mul] using scaled_mul n 0 p x
    simp [he]
  | succ j ih =>
    have ht : Icc 2 (j.succ + 1) = insert (j + 2) (Icc 2 (j + 1)) := by
      ext i
      simp only [mem_Icc, mem_insert]
      omega
    rw [ht, sum_insert (by simp), Nat.cast_succ]
    linarith only [ih, noise_increment hn hz hp hs hL j]

/-- Single-prefix form of (12) for every maximizing shift-supported output. -/
theorem noise_telescope {A : ZMod (P n) → ZMod (P n) → ℝ}
    (hn : n ≤ 10 ^ 7) (hz : ¬ (3 : ℤ) ∣ z)
    (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1) (hj : 5 ≤ j) (hj' : j ≤ 18)
    (hL : 2 ^ 293 ≤ L)
    (h : Transport (fun x y => y - x ∈ shifts n (j * 166) z 1) (scaled n (j * 166) p) q A)
    (ho : EntOptimal (fun x y => y - x ∈ shifts n (j * 166) z 1) (scaled n (j * 166) p) q) :
    noise q (2 ^ (j * 166) * L) ≤
      noise p L + 125 / 12 * (∑ i ∈ Icc 2 (j + 1), cap n z p i) + 0.000000019 := by
  have hpos : 0 < L := lt_of_lt_of_le (by positivity) hL
  have ht := noise_optimal (cap_nonempty n hz (by omega : 2 ≤ j)) h ho
    (by positivity : 0 < 2 ^ (j * 166) * L)
  refine ht.trans ((noise_scaled_le hn hz hp hs hL j).trans (add_le_add le_rfl ?_))
  linarith only [show (j : ℝ) ≤ 18 by exact_mod_cast hj']

end FourRoute.Sweep
end
