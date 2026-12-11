module

public import Level.Route.MDefs

/-! # Layout of a list of binary marks in successive rows of sixty entries -/

@[expose] public section
namespace Route.Moment
open Finset

def Layout : Prop :=
  ∀ (m r j : ℕ), j ≤ r → ∀ w : ℤ, Marks coeff m j w →
    ∃ b : ℕ → ℕ → ℕ,
    (∀ i < numRows r,
      b i 1 ≤ m + 60 ∧ 0 < b i 60 ∧
      (∀ k : ℕ, 1 ≤ k → k < 60 → b i (k+1) < b i k) ∧
      ∀ k < 60, b i (k + 1) ≤ m + 60) ∧
    (∑ i ∈ range (numRows r), (tail (b i) - 3^61)) ≡
      6*w [ZMOD (2 : ℤ)^(m + 1)]

end Route.Moment
