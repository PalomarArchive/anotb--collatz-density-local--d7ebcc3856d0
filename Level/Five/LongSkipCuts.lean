module

public import Mathlib.Data.Nat.Log

/-!
# Binary cuts for skips of at least 6000 bits

The prefix length rounds `u / 10` up. The last block has the smallest
length `h` for which the orbit of three has period greater than `u`.
-/

@[expose] public section

namespace CollatzLocal.Five.LongSkip

def k (u : ℕ) : ℕ := (u + 9) / 10
def r (u : ℕ) : ℕ := Nat.log 2 u + 2
def h (u : ℕ) : ℕ := r u + 1
def M (u : ℕ) : ℕ := u + h u - k u

theorem k_bounds (u : ℕ) : u ≤ 10 * k u ∧ 10 * k u < u + 10 := by
  unfold k
  omega

theorem k_le (u : ℕ) : k u ≤ u := by
  have := k_bounds u
  omega

theorem length (u : ℕ) : k u + M u = u + h u := by
  unfold M
  have := k_le u
  omega

theorem r_min (u : ℕ) : 2 ≤ r u := by unfold r; omega

theorem period_gt (u : ℕ) : u < 2 ^ (h u - 2) := by
  rw [show h u - 2 = Nat.log 2 u + 1 by unfold h r; omega]
  exact Nat.lt_pow_succ_log_self (by decide) u

theorem h_least {u n : ℕ} (hu : 6000 ≤ u) (hn : u < 2 ^ (n - 2)) : h u ≤ n := by
  have := Nat.log_lt_of_lt_pow (by omega : u ≠ 0) hn
  unfold h r
  omega

private theorem log_bound {n : ℕ} (hn : 13 ≤ n) : 2000 * (n + 3) ≤ 7 * 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n _ ih => rw [Nat.pow_succ]; omega

theorem h_small {u : ℕ} (hu : 6000 ≤ u) : 2000 * h u ≤ 7 * u := by
  unfold h r
  by_cases hn : 13 ≤ Nat.log 2 u
  · have hl := log_bound hn
    have hp := Nat.pow_log_le_self 2 (by omega : u ≠ 0)
    omega
  · omega

theorem M_lower (u : ℕ) : 9 * u ≤ 10 * M u := by
  have := k_bounds u
  have hl := length u
  unfold h at hl
  omega

theorem M_upper {u : ℕ} (hu : 6000 ≤ u) : M u < u := by
  have := k_bounds u
  have hl := length u
  have hh := h_small hu
  omega

theorem M_min {u : ℕ} (hu : 6000 ≤ u) : 63 ≤ M u := by
  have := M_lower u
  omega

theorem period {u : ℕ} (hu : 6000 ≤ u) : M u < 2 ^ (r u - 1) := by
  have hp := period_gt u
  rw [show h u - 2 = r u - 1 by unfold h; omega] at hp
  exact (M_upper hu).trans hp

theorem r_gap {u : ℕ} (hu : 6000 ≤ u) : 3 * r u < 2 * M u - 3 := by
  have := M_lower u
  have hh := h_small hu
  unfold h at hh
  omega

end CollatzLocal.Five.LongSkip
end
