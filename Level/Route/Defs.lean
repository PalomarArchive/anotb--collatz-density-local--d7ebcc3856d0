module

public import Level.FixedTime.RowBudget
public import Mathlib.Combinatorics.Additive.PluenneckeRuzsa

/-! # Deterministic additive routing: shared definitions -/

@[expose] public section

open Finset
open scoped Pointwise

namespace Route

def w (n : ℕ) : ℕ := (n + 149) / 150
def width (n : ℕ) : ℕ := 4 * w n
def bits (n : ℕ) : ℕ := 60 * width n
def rows (n : ℕ) : ℕ := 6 * (w n / 5 + 1) + 12
def extra : ℕ := 2 * 3 ^ 62 + 1000000
def cost (n : ℕ) : ℕ := rows n + extra
def period : ℕ := 2 * 3 ^ 62
def Q : ℤ := 3 ^ 63
def P (n : ℕ) : ℕ := 3 ^ (n - 1)
instance (n : ℕ) : NeZero (P n) := ⟨by unfold P; positivity⟩

def Valid (n : ℕ) (b : ℕ → ℕ) : Prop :=
  b 0 < 4 * n ∧ 0 < b 60 ∧ ∀ j < 60, b (j+1) < b j

def tail (b : ℕ → ℕ) : ℤ :=
  (∑ j ∈ range 60, (3 : ℤ) ^ (j+1) * 2 ^ b (j+1)) + 3 ^ 61

def H (b : ℕ → ℕ) : ℤ := 2 ^ b 0 + tail b
def base (n : ℕ) (z y : ℤ) : ℤ := 2 ^ (4*n) * z - 3 ^ 62 * y

noncomputable def shifts (n : ℕ) (z y : ℤ) : Finset (ZMod (P n)) := by
  classical
  exact univ.filter (fun t => ∃ (b : ℕ → ℕ) (v : ℤ),
    Valid n b ∧ base n z y - H b = Q * v ∧ (v : ZMod (P n)) = t)

theorem mem_shifts {n : ℕ} {z y : ℤ} {t : ZMod (P n)} :
    t ∈ shifts n z y ↔ ∃ (b : ℕ → ℕ) (v : ℤ),
      Valid n b ∧ base n z y - H b = Q * v ∧ (v : ZMod (P n)) = t := by
  classical
  simp [shifts]

def Size (n : ℕ) : Prop := 2 ^ 120 ≤ n ∧ n ≤ 2 ^ 70000

def Digit (u : ℕ) (x : ℤ) : Prop :=
  ∃ (a b : ℕ → ℕ), (∀ i < 6 * (u / 5 + 1) + 12, a i < 4*u ∧ b i < 4*u) ∧
    (∑ i ∈ range (6 * (u / 5 + 1) + 12), ((2 : ℤ) ^ a i - 2 ^ b i)) ≡ x [ZMOD (2 : ℤ) ^ (4*u)]

def Covers (n : ℕ) : Prop :=
  ∀ (z y : ℤ), ¬ (3 : ℤ) ∣ z →
    cost n • shifts n z y - cost n • shifts n z y = univ

end Route
