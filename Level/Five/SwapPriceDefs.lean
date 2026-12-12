module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Prices at the first and second cuts for short skips

The depth left after each count is truncated at zero. This preserves the
price since all depths at most one have the same exhaustion charge.
-/

@[expose] public section

namespace CollatzLocal.Five.Swap

open Finset

def s0 (n : ℕ) : ℕ := max 15 (200 * n / 317 + 1)

def suffix (n : ℕ) : ℕ := if n ≤ 9 then 2 else if n ≤ 90 then 8 else 52

def upper (n : ℕ) : ℕ := if n ≤ 9 then 737133019 else if n ≤ 90 then 979621289 else 967618410

noncomputable def t : ℝ := 41 / 40

noncomputable def p (m l : ℕ) : ℝ := (m.choose l : ℝ) / 2 ^ m

noncomputable def R (d : ℕ) : ℝ :=
  if 4 ≤ d then 1 else if d = 3 then 23 / 20 else if d = 2 then 33 / 20 else 49 / 20

noncomputable def A (m d : ℕ) : ℝ :=
  ∑ l ∈ range (m + 1), p m l * t ^ l *
    (if 4 ≤ d - l then |1 - 2 * (l : ℝ) / m| else R (d - l))

noncomputable def B (m : ℕ) : ℝ := 11 * ((m : ℝ) - 1) / 56 * (163 / 160 : ℝ) ^ m

/-- The price of taking the cheaper option at each first-cut count. -/
noncomputable def cost (m k s : ℕ) : ℝ :=
  ∑ j ∈ range (k + 1), p k j * t ^ j *
    min (R (s - j)) (A m (s - j) + B m * 3 ^ j / 2 ^ k)

theorem suffix_bounds {n : ℕ} (hn : 2 ≤ n) : 2 ≤ suffix n ∧ suffix n ≤ n := by
  unfold suffix
  split_ifs <;> omega

end CollatzLocal.Five.Swap
end
