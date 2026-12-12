module

public import Level.Five.BlockDefs

/-!
# A binary neighborhood with ordered coefficients

The low-bit recursion changes the additive offset and sometimes shifts
the coefficient list. The multiplier stays fixed throughout.
-/

@[expose] public section
namespace FourRoute
open Finset
open Route.Moment (Marks)

/-- Volume expansion for the four-letter rule on 166 bits. -/
def Harper166 : Prop :=
  ∀ {X Y : Finset ℕ}, X ⊆ range (2 ^ 166) → Y ⊆ range (2 ^ 166) →
    (∀ x ∈ X, ∀ y < 2 ^ 166, Hit 166 3 x y → y ∈ Y) →
      ((X.card : ℝ) / 2 ^ 166) ^ (113 / 125 : ℝ) ≤ (Y.card : ℝ) / 2 ^ 166

namespace Harper

/-- Every available destination in the m-bit cube belongs to Y. -/
def Covers (m r : ℕ) (b e : ℤ) (c : ℕ → ℤ) (X Y : Finset ℕ) : Prop :=
  ∀ x ∈ X, ∀ y : ℕ, y < 2 ^ m → ∀ j ≤ r, ∀ w : ℤ, Marks c m j w →
    w ≡ b * ((y : ℤ) - x) + e [ZMOD (2 : ℤ) ^ m] → y ∈ Y

/-- Number of words having strictly fewer than i ones. -/
def ball (m i : ℕ) : ℕ := ∑ k ∈ range i, m.choose k

@[simp] theorem ball_zero (m : ℕ) : ball m 0 = 0 := by simp [ball]

@[simp] theorem ball_one (m : ℕ) : ball m 1 = 1 := by simp [ball]

theorem ball_next (m i : ℕ) : ball m (i + 1) = ball m i + m.choose i :=
  sum_range_succ _ _

theorem ball_mono (m : ℕ) : Monotone (ball m) :=
  monotone_nat_of_le_succ fun i => by rw [ball_next]; omega

theorem ball_full (m : ℕ) : ball m (m + 1) = 2 ^ m := Nat.sum_range_choose m

theorem ball_succ (m i : ℕ) : ball (m + 1) (i + 1) = ball m (i + 1) + ball m i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [ball_next (m + 1), ih, Nat.choose_succ_succ', ball_next m (i + 1), ball_next m i]
    omega

end Harper
end FourRoute
end
