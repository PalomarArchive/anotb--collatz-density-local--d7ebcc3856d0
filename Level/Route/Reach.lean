module

public import Level.Route.Defs

/-! # Residue classes and paths indexed by the number of blocks -/

@[expose] public section

namespace Route

def PeriodicAt (n : ℕ) (f : ℤ → Prop) : Prop :=
  ∀ a b : ℤ, a ≡ b [ZMOD (3 : ℤ) ^ n] → (f a ↔ f b)

def Routes (q : ℕ) (a : ℤ) (i : ℕ) (x : ℤ) : Prop :=
  ∀ u : ℕ, Odd u → (u : ℤ) ≡ x [ZMOD (3 : ℤ) ^ (q + 62 * i)] →
    ∃ t : ℕ, Odd t ∧ collatzAccel^[62 * i] t = u ∧ (t : ℤ) ≡ a [ZMOD (3 : ℤ) ^ q] ∧
      2 ^ (100000 * i) * u ≤ t ∧ t ≤ 2 ^ (4 * i * (q + 62 * i)) * u

theorem routes_per (q : ℕ) (a : ℤ) (i : ℕ) : PeriodicAt (q + 62 * i) (Routes q a i) := by
  intro x y he
  exact ⟨fun h u ho hu => h u ho (hu.trans he.symm), fun h u ho hu => h u ho (hu.trans he)⟩

def Link (n : ℕ) (p r : ℤ → Prop) : Prop :=
  ∀ (z y : ℤ), ¬ (3 : ℤ) ∣ z → ¬ (3 : ℤ) ∣ y →
    ∀ (u t : ZMod (P n)), t ∈ shifts n z y →
      p (y + 3 * (((2 : ZMod (P n)) ^ (4 * n) * u + t).val : ℤ)) → r (z + Q * (u.val : ℤ))

def AllRoutes (q i : ℕ) : Prop :=
  ∀ a : ℤ, ¬ (3 : ℤ) ∣ a → Routes q a i 1

end Route
