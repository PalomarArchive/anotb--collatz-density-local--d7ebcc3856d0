module

public import Level.Five.SwapPriceDefs

/-!
# Exact binomial rows for the swap comparison

The factor 80ⁿ clears the weighted probability at length n. Each
successive coefficient is obtained by a single exact division.
-/

@[expose] public section

namespace CollatzLocal.Five.Swap

open Finset

def weight (n j : ℕ) : ℕ := n.choose j * 41 ^ j * 40 ^ (n - j)

theorem weight_succ (n j : ℕ) :
    weight n (j + 1) = weight n j * (n - j) * 41 / (40 * (j + 1)) := by
  unfold weight
  rcases Nat.lt_or_ge j n with h | h
  · apply Nat.eq_div_of_mul_eq_right (Nat.mul_ne_zero (by decide) (Nat.succ_ne_zero _))
    rw [show n - j = n - (j + 1) + 1 by omega, pow_succ, pow_succ]
    have hc : n.choose (j + 1) * (j + 1) = n.choose j * (n - (j + 1) + 1) := by
      rw [Nat.choose_succ_right_eq, show n - (j + 1) + 1 = n - j by omega]
    rw [show 40 * (j + 1) * (n.choose (j + 1) * (41 ^ j * 41) * 40 ^ (n - (j + 1))) =
      n.choose (j + 1) * (j + 1) * (41 ^ j * 41) * (40 ^ (n - (j + 1)) * 40) by ac_rfl,
      hc]
    ac_rfl
  · simp [Nat.choose_eq_zero_of_lt (show n < j + 1 by omega), Nat.sub_eq_zero_of_le h]

def rowAux (n : ℕ) (f : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | r + 1, j, w => w * f j + rowAux n f r (j + 1) (w * (n - j) * 41 / (40 * (j + 1)))

def row (n : ℕ) (f : ℕ → ℕ) : ℕ := rowAux n f (n + 1) 0 (40 ^ n)

theorem row_eq (n : ℕ) (f : ℕ → ℕ) :
    row n f = ∑ j ∈ range (n + 1), weight n j * f j := by
  have aux (r j : ℕ) :
      (∑ i ∈ range j, weight n i * f i) + rowAux n f r j (weight n j) =
      ∑ i ∈ range (j + r), weight n i * f i := by
    induction r generalizing j with
    | zero => simp [rowAux]
    | succ r ih =>
      rw [rowAux, ← weight_succ, ← add_assoc, ← sum_range_succ,
        show j + r.succ = j + 1 + r by omega]
      exact ih (j + 1)
  have h0 : weight n 0 = 40 ^ n := by simp [weight]
  simpa only [range_zero, sum_empty, zero_add, h0, row] using aux (n + 1) 0

def ratio (d : ℕ) : ℕ :=
  if 4 ≤ d then 20 else if d = 3 then 23 else if d = 2 then 33 else 49

def charge (m d l : ℕ) : ℕ :=
  if 4 ≤ d - l then 20 * ((m - 2 * l) + (2 * l - m)) else m * ratio (d - l)

def unit20 (m : ℕ) : ℕ := 14 * m * 160 ^ m

def L (m : ℕ) : ℕ := 20 * unit20 m

def A' (m d : ℕ) : ℕ := 14 * 2 ^ m * row m (charge m d)

def B' (m : ℕ) : ℕ := 55 * m * (m - 1) * 163 ^ m

/-- Integer numerator at the common denominator 160ᵏ L. -/
def numerator (m k s : ℕ) (a : ℕ → ℕ) : ℕ :=
  row k fun j => min (2 ^ k * unit20 m * ratio (s - j))
    (2 ^ k * a (min (m + 4) (s - j)) + 3 ^ j * B' m)

theorem A'_clip (m d : ℕ) : A' m (min (m + 4) d) = A' m d := by
  rcases le_total d (m + 4) with hd | hd
  · rw [min_eq_right hd]
  rw [min_eq_left hd, A', A', row_eq, row_eq]
  congr 1
  apply sum_congr rfl
  intro l hl
  have hl' := mem_range.mp hl
  simp [charge, show 4 ≤ m + 4 - l by omega, show 4 ≤ d - l by omega]

def checkRange (f : ℕ → Bool) (lo : ℕ) : ℕ → Bool
  | 0 => true
  | r + 1 => checkRange f lo r && f (lo + r)

theorem checkRange_sound {f : ℕ → Bool} {lo r n : ℕ}
    (hc : checkRange f lo r = true) (h₁ : lo ≤ n) (h₂ : n < lo + r) : f n = true := by
  induction r with
  | zero => omega
  | succ r ih =>
    rw [checkRange, Bool.and_eq_true] at hc
    rcases eq_or_lt_of_le (show n ≤ lo + r by omega) with he | he
    · exact he.symm ▸ hc.2
    · exact ih hc.1 he

end CollatzLocal.Five.Swap
end
