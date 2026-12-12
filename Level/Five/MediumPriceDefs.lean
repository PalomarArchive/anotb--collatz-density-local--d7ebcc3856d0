module

public import Level.Five.SwapPriceDefs

/-!
# Prices for the intermediate binary cuts

The smallest possible integer depth fixes the retained lower count.
For either choice of cut the high-count charge is assessed on the
longer word. The lower charge uses just the prefix.
-/

@[expose] public section
namespace CollatzLocal.Five.Medium

open Finset

def s₀ (u : ℕ) : ℕ := 200 * (u + 1) / 317 + 1

def d (u : ℕ) : ℕ := s₀ u - 205

noncomputable def b : ℝ := 158 / 157

noncomputable def c (u : ℕ) : ℝ := (b / Swap.t) ^ d u

noncomputable def main (u k : ℕ) (A E : ℝ) : ℝ :=
  ∑ j ∈ range (k + 1), Swap.p k j * (c u * Swap.t ^ j * min 1 (A + E * 3 ^ j / 2 ^ k))

noncomputable def high (n s : ℕ) : ℝ :=
  ∑ x ∈ range (n + 1), Swap.p n x * (if s ≤ x + 3 then 1 else 0)

noncomputable def low (u k : ℕ) : ℝ :=
  b ^ d u * ∑ j ∈ range (k + 1), Swap.p k j * (if j < d u then 1 else 0)

noncomputable def cost (u k M s : ℕ) (P A E : ℝ) : ℝ :=
  main u k A E + P * high (k + M) s + low u k

end CollatzLocal.Five.Medium
end
