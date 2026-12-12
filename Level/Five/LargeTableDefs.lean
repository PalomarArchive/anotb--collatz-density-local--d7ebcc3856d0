module

public import Level.Five.MediumPriceDefs

/-!
# Integer certificates for the three-slope price

An interval uses the left endpoint for the decreasing coefficients
and count factor. The increasing powers use the right endpoint.
All six prices and the upper tail are stored in ten-thousandths.
-/

@[expose] public section
namespace CollatzLocal.Five.Large

structure Fraction where
  num : ℕ
  den : ℕ

def Fraction.mul (x y : Fraction) : Fraction := ⟨x.num * y.num, x.den * y.den⟩
def Fraction.pow (x : Fraction) (n : ℕ) : Fraction := ⟨x.num ^ n, x.den ^ n⟩

def Fits (x : Fraction) (a e : ℕ) : Prop :=
  0 < x.den ∧ x.num * 10000 ^ e ≤ a ^ e * x.den

instance (x : Fraction) (a e : ℕ) : Decidable (Fits x a e) := by unfold Fits; infer_instance

def growthSq (y : ℕ) : Fraction :=
  if y ≤ 1158 then ((Fraction.mk 158 157).pow (y - 205)).pow 2
  else (((Fraction.mk 158 157).pow 953).pow 2).mul ((Fraction.mk y 1158).pow 5)

def coeffSq (y q : ℕ) : Fraction :=
  (growthSq y).mul (((Fraction.mk q (q + 1)).pow (y - 205)).pow 2)

def sFrac (q : ℕ) : Fraction := ⟨q ^ 2 + (q + 1) ^ 2, 2 * q ^ 2⟩
def jFrac (q : ℕ) : Fraction := ⟨q ^ 2 + q + 1, q ^ 2⟩
def zFrac (q : ℕ) : Fraction := ⟨2 * q + 1, 2 * q⟩

def countSq (k M q : ℕ) (L a : Fraction) : Fraction :=
  (L.pow 2).mul ((a.mul ((sFrac q).pow k)).mul ((jFrac q).pow M))

def errorSq (k n q : ℕ) (a : Fraction) : Fraction :=
  let z := (Fraction.mk 30 1).mul ((Fraction.mk 9692 10000).pow k)
  ((z.mul ((zFrac q).pow n)).pow 2).mul a

def tail (y n : ℕ) : Fraction :=
  ((Fraction.mk 9 1).mul ((Fraction.mk 41 60).pow y)).mul ((Fraction.mk 5 4).pow n)

def PricePass (k n q : ℕ) (L a : Fraction) (H E : ℕ) : Prop :=
  Fits (countSq k (n - k) q L a) H 2 ∧ Fits (errorSq k n q a) E 2

instance (k n q : ℕ) (L a : Fraction) (H E : ℕ) : Decidable (PricePass k n q L a H E) := by
  unfold PricePass
  infer_instance

/-- The two root bounds are R/100000 from above and G/1000 from below. -/
structure Cell where
  hi : ℕ
  R : ℕ
  G : ℕ
  hT : ℕ
  hB : ℕ
  hC : ℕ
  eT : ℕ
  eB : ℕ
  eC : ℕ
  hTail : ℕ

def Cell.factor (x : Cell) : Fraction := ⟨38100000, x.G * (100000 - x.R)⟩
def Cell.extra (x : Cell) : ℕ := x.eT + x.eB + x.eC + x.hTail

def Cell.Roots (x : Cell) (M : ℕ) : Prop :=
  63 ≤ M ∧ x.R < 100000 ∧ 0 < x.G ∧
  42 * 100000 ^ 2 ≤ x.R ^ 2 * (2 * M - 3) ∧
  x.G ^ 4 ≤ M ^ 3 * 1000 ^ 4

instance (x : Cell) (M : ℕ) : Decidable (x.Roots M) := by unfold Cell.Roots; infer_instance

def Cell.Valid (x : Cell) (k lo : ℕ) : Prop :=
  let y := Medium.s₀ lo
  let n := x.hi + 15
  205 ≤ y ∧ x.Roots (lo + 15 - k) ∧
  PricePass k n 40 x.factor (coeffSq y 40) x.hT x.eT ∧
  PricePass k n 157 x.factor (coeffSq y 157) x.hB x.eB ∧
  PricePass k n 462 x.factor ⟨1, 1⟩ x.hC x.eC ∧
  Fits (tail y n) x.hTail 1 ∧ x.extra < 9900 ∧
  x.hT ^ 2 + x.hB ^ 2 + x.hC ^ 2 < (9900 - x.extra) ^ 2

instance (x : Cell) (k lo : ℕ) : Decidable (x.Valid k lo) := by unfold Cell.Valid; infer_instance

def check (k : ℕ) (last : ℕ) : ℕ → List Cell → Bool
  | lo, [] => decide (last < lo)
  | lo, x :: xs => decide (x.Valid k lo) && check k last (x.hi + 1) xs

def Covered (k start last : ℕ) : Prop :=
  ∀ u, start ≤ u → u ≤ last → ∃ (lo : ℕ) (x : Cell), lo ≤ u ∧ u ≤ x.hi ∧ x.Valid k lo

theorem covered_of_check {k first last : ℕ} {xs : List Cell} (hc : check k last first xs = true) :
    Covered k first last := by
  induction xs generalizing first with
  | nil =>
    rw [check, decide_eq_true_eq] at hc
    intro u h₁ h₂
    omega
  | cons x xs ih =>
    rw [check, Bool.and_eq_true, decide_eq_true_eq] at hc
    intro u h₁ h₂
    rcases le_or_gt u x.hi with h | h
    · exact ⟨first, x, h₁, h, hc.1⟩
    exact ih hc.2 u h h₂

end CollatzLocal.Five.Large
end
