module

public import Level.Route.Transfer

/-! # A weighted binary estimate for inverse routing -/

@[expose] public section
namespace Route.Moment
open Finset Real
open scoped Pointwise

def Window (n : ℕ) : Prop := 2^121 ≤ n ∧ n ≤ 2^130

def coeff (i : ℕ) : ℤ := 3 ^ (59 - i % 60)

def Marks (c : ℕ → ℤ) (m j : ℕ) (w : ℤ) : Prop :=
  ∃ f : ℕ → ℕ, (∀ i < j, f i < m) ∧
    (∀ i k : ℕ, i < k → k < j → f i < f k) ∧
    w = ∑ i ∈ range j, c i * 2 ^ f i

def Hit (m r x y : ℕ) : Prop :=
  ∃ j ≤ r, ∃ w : ℤ, Marks coeff m j w ∧
    w ≡ (3 : ℤ)^62 * ((y : ℤ) - x) [ZMOD (2 : ℤ)^m]

noncomputable def dest (m : ℕ) (X : Finset ℕ) (r : ℕ) : Finset ℕ := by
  classical
  exact (range (2^m)).filter fun y => ∃ x ∈ X, Hit m r x y

def numRows (r : ℕ) : ℕ := (r + 59) / 60

def pay (r : ℕ) : ℕ := numRows r + 2 * extra

def pt (n x : ℕ) : ZMod (P n) := -(2 : ZMod (P n)) * x

def lifts (n : ℕ) (A : Finset (ZMod (P n))) : Finset ℕ :=
  (range (2^bits n)).filter fun x => pt n x ∈ A

def Encodes (n : ℕ) (T : Finset (ZMod (P n))) : Prop :=
  T.Nonempty ∧ ∀ r ≤ bits n, ∃ b : ℤ, ∀ j ≤ r, ∀ w : ℤ, Marks coeff (bits n) j w →
    ∃ v : ℤ, (v : ZMod (P n)) ∈ numRows r • T ∧
      Q * (v - b) ≡ -6 * w [ZMOD (2 : ℤ)^(bits n + 1)] ∧
      |Q * (v - b)| ≤ (numRows r : ℤ) * 2^(bits n + period + 200)

def Repairs (n : ℕ) (T : Finset (ZMod (P n))) : Prop :=
  ∃ b : ZMod (P n), ∀ c : ℤ, |c| < (2 : ℤ)^extra →
    b + (2 : ZMod (P n))^(bits n + 1) * (c : ZMod (P n)) ∈ (2 * extra) • T

def Realizes (n : ℕ) (T : Finset (ZMod (P n))) : Prop :=
  T.Nonempty ∧ ∀ r ≤ bits n, ∃ b : ZMod (P n), ∀ x y : ℕ,
    x < 2^bits n → y < 2^bits n → Hit (bits n) r x y →
    pt n y - pt n x + b ∈ pay r • T

noncomputable def volume (m : ℕ) (X : Finset ℕ) : ℝ := (X.card : ℝ) / 2^m

def Lower : Prop :=
  ∀ (m : ℕ) (X : Finset ℕ), X ⊆ range (2^m) →
    ∀ (t : ℝ), 0 < t → ∀ (F : ℕ → ℝ), (∀ y < 2^m, 0 ≤ F y) →
    (∀ x ∈ X, ∀ y < 2^m, ∀ r ≤ m, Hit m r x y → exp (-t * r) ≤ F y) →
    sqrt (volume m X) * exp (-(m : ℝ) * t^2 / 8) ≤
      (∑ y ∈ range (2^m), F y) / 2^m

def Upper : Prop :=
  ∀ (m : ℕ) (X : Finset ℕ) (t g B : ℝ), 0 < t → 0 ≤ g → 0 ≤ B →
    g ≤ 60 * t * (44 / 45) →
    (∀ r ≤ m, volume m (dest m X r) ≤ B * exp (g * r / 60)) →
    ∃ F : ℕ → ℝ, (∀ y < 2^m, 0 ≤ F y) ∧
      (∀ x ∈ X, ∀ y < 2^m, ∀ r ≤ m, Hit m r x y → exp (-t * r) ≤ F y) ∧
      (∑ y ∈ range (2^m), F y) / 2^m ≤ B * exp (45 * g / (60 * t))

def LiftBounds : Prop := ∀ (n : ℕ), Window n → ∀ A : Finset (ZMod (P n)),
    999 / 1000 * ((A.card : ℝ) / P n) ≤ volume (bits n) (lifts n A) ∧
    volume (bits n) (lifts n A) ≤ 1001 / 1000 * ((A.card : ℝ) / P n)

def CostBound : Prop :=
  ∀ (n : ℕ), Window n → ∀ (X : Finset ℕ), X ⊆ range (2^bits n) →
    ∀ d g : ℝ, 1/2 ≤ d → 0 ≤ g →
    999/1000 * exp (-d) ≤ volume (bits n) X →
    (∀ r ≤ bits n, volume (bits n) (dest (bits n) X r) ≤
      (1001/1000 * exp (-d) * exp (g * (2 * (extra : ℝ) + 1))) * exp (g * r / 60)) →
    88 * sqrt d / sqrt n ≤ g ∨ d / 2^105 ≤ g

noncomputable def phi (d : ℝ) : ℝ := sqrt d + 2^50 * log d

def Grows (n : ℕ) (T : Finset (ZMod (P n))) : Prop :=
  T.Nonempty ∧ ∀ A : Finset (ZMod (P n)), A.Nonempty →
    1/2 ≤ loss n (A + T).card →
    phi (loss n (A + T).card) + 44 / sqrt n ≤ phi (loss n A.card)

def Each (n : ℕ) : Prop := ∀ z y : ℤ, ¬ (3 : ℤ) ∣ z →
  Grows n (shifts n z y) ∧ Grows n (-(shifts n z y))

def Drops (n k m l : ℕ) : Prop :=
  loss m l ≤ loss n k ∧ (1/2 ≤ loss m l →
   phi (loss m l) + (44 : ℝ)/sqrt (min n m) ≤ phi (loss n k))

def StepBounds : Prop :=
  ∀ {n : ℕ} {p r : ℤ → Prop}, Window n → Each n → Link n p r →
    ∀ {y z : ℤ}, ¬ (3 : ℤ) ∣ y → ¬ (3 : ℤ) ∣ z →
    ((fiber n p y).Nonempty →
      (fiber (n+62) r z).Nonempty ∧
      Drops n (fiber n p y).card (n+62) (fiber (n+62) r z).card) ∧
    ((fiber (n+62) (fun x => ¬ r x) z).Nonempty →
      (fiber n (fun x => ¬ p x) y).Nonempty ∧
      Drops (n+62) (fiber (n+62) (fun x => ¬ r x) z).card n
        (fiber n (fun x => ¬ p x) y).card)

def Endpoint (q : ℕ) : Prop :=
  let r := q + 62 * (q / 24)
  let u := q + 62 * q
  phi (log (P q : ℝ)) < phi (1/2) + (44/31) * (sqrt r - sqrt q) ∧
  phi (log (P u : ℝ)) < phi (1/2) + (44/31) * (sqrt u - sqrt r)

theorem phi_mono {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : phi a ≤ phi b :=
  add_le_add (sqrt_le_sqrt hab)
    (mul_le_mul_of_nonneg_left (log_le_log ha hab) (by positivity))

end Route.Moment
