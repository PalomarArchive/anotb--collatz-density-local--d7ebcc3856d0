module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# The short entry schedule with reset at 2^31

Generation j has length S j and cumulative count radius R j.
The block indexed by j extends it to generation j + 1. Comparisons
use the next two blocks, including the reset block when j = 94.
-/

@[expose] public section

namespace CollatzLocal.Five
namespace Entry

def threshold : ℕ := 2147483648

def lengthOf (s : ℕ) : ℕ :=
  ((if s < threshold then 105 else 120) * s + 999) / 1000

def radNum (j s : ℕ) : ℕ :=
  if s < threshold then 289 * lengthOf s * (100 + j) else 9 * s

def radDen (s : ℕ) : ℕ := if s < threshold then 2500 else 4

def radiusOf (j s : ℕ) : ℕ := Nat.sqrt ((radNum j s - 1) / radDen s) + 1

def S : ℕ → ℕ
  | 0 => 177241
  | j + 1 => S j + lengthOf (S j)

def B (j : ℕ) : ℕ := lengthOf (S j)

def r (j : ℕ) : ℕ := radiusOf j (S j)

def R : ℕ → ℕ
  | 0 => 1263
  | j + 1 => R j + r j

def bound (v : ℕ) : ℕ := (751 * (2 * v + 1) + 999) / 1000

/-- A positive integer square root rounded up. -/
def Root (a b w : ℕ) : Prop :=
  0 < w ∧ b * (w - 1) ^ 2 < a ∧ a ≤ b * w ^ 2

instance (a b w : ℕ) : Decidable (Root a b w) := by
  unfold Root
  infer_instance

structure Stage where
  j : ℕ
  S : ℕ
  R : ℕ
  B : ℕ
  r : ℕ
  B' : ℕ
  r' : ℕ
  K : ℕ
  c : ℕ

structure Band where
  m : ℕ
  n : ℕ
  H : ℕ
  w : ℕ

def Stage.l (x : Stage) : ℕ := (x.B + 1) / 2 - x.r
def Stage.h (x : Stage) : ℕ := x.B / 2 + x.r
def Stage.Q (x : Stage) : ℕ := x.h + (x.B' / 2 + x.r')

/-- The row agrees with the unique prefix schedule through the second block. -/
def Stage.At (x : Stage) : Prop :=
  x.S = Entry.S x.j ∧ x.R = Entry.R x.j ∧ x.B = Entry.B x.j ∧ x.r = Entry.r x.j ∧
  x.B' = Entry.B (x.j + 1) ∧ x.r' = Entry.r (x.j + 1)

def Stage.Windows (x : Stage) : Prop :=
  x.B = lengthOf x.S ∧ x.B' = lengthOf (x.S + x.B) ∧
  Root (radNum x.j x.S) (radDen x.S) x.r ∧
  Root (radNum (x.j + 1) (x.S + x.B)) (radDen (x.S + x.B)) x.r' ∧
  0 < x.l ∧ x.l ≤ x.h ∧ x.h ≤ x.B ∧
  x.r' < (x.B' + 1) / 2 ∧ x.B' / 2 + x.r' ≤ x.B'

def Stage.Packing (x : Stage) : Prop :=
  1585 * x.Q ≤ 1000 * (x.B + x.B') ∧ 1585 * x.h ≤ 1000 * x.B ∧
  1585 * (2 * (x.R + x.Q) + x.S) ≤ 2000 * (x.S - 40) ∧
  1585 * (2 * x.R + x.S) + 1170 * x.B ≤ 2000 * (x.S - 100)

def Stage.Valid (x : Stage) : Prop :=
  x.j < 95 ∧ 177241 ≤ x.S ∧ x.S < threshold ∧
  (threshold ≤ x.S + x.B ↔ x.j = 94) ∧
  x.R ^ 2 ≤ 54 ^ 2 * x.S ∧ x.R + 8 ≤ x.S / 2 ∧
  x.K = bound x.R ∧ 30 ≤ x.c ∧ x.c ≤ 40 ∧
  2 ^ (x.c - 1) < 400000 * x.K ∧ 400000 * x.K ≤ 2 ^ x.c ∧
  x.Windows ∧ x.Packing

instance (x : Stage) : Decidable x.Windows := by unfold Stage.Windows; infer_instance
instance (x : Stage) : Decidable x.Packing := by unfold Stage.Packing; infer_instance
instance (x : Stage) : Decidable x.Valid := by unfold Stage.Valid; infer_instance

def Band.dmin (b : Band) : ℕ := (b.H + 1) / 2 - b.w
def Band.dmax (b : Band) : ℕ := b.H / 2 + b.w
def Band.s (b : Band) : ℕ := b.m - b.dmax
def Band.t (b : Band) : ℕ := b.m + 1 - b.dmin

/-- The residual conductor range lies in [1158, 52160488]. -/
def Band.Valid (b : Band) (x : Stage) : Prop :=
  b.m < b.n ∧ b.n ≤ x.Q ∧
  b.n = min (if b.m < x.h then x.h else x.Q) (26 * b.m / 25) ∧
  b.H = (1585 * b.n + 999) / 1000 ∧
  b.H ≤ (if b.m < x.h then x.B else x.B + x.B') ∧
  Root (7 * (x.c + 1) * b.H) 20 b.w ∧ b.w ≤ (b.H + 1) / 2 ∧
  b.dmin ≤ b.dmax ∧ b.dmax ≤ b.H ∧ b.dmax + 1158 ≤ b.m + 1 ∧
  b.n - b.dmin ≤ 52160488

instance (b : Band) (x : Stage) : Decidable (b.Valid x) := by
  unfold Band.Valid
  infer_instance

/-- A contiguous sequence of bands from m to the joint upper count. -/
def Bands (x : Stage) : ℕ → List Band → Prop
  | m, [] => m = x.Q
  | m, b :: bs => b.m = m ∧ b.Valid x ∧ Bands x b.n bs

noncomputable def Band.integral (b : Band) : ℝ :=
  1000 ^ 5 / 4 * (1 / (b.s : ℝ) ^ 4 - 1 / (b.t : ℝ) ^ 4)

def Band.cost (b : Band) (h : ℕ) : ℕ := if b.m < h then 8 else 4

def Stage.loss (x : Stage) (bs : List Band) : ℕ := (bs.map fun b => b.cost x.h).sum

noncomputable def Stage.eSq (x : Stage) (bs : List Band) : ℝ :=
  (x.K : ℝ) * ((6716 + 7000 * (x.c : ℝ)) / 2616) * (0.00001 : ℝ) ^ 2 *
    (bs.map Band.integral).sum

noncomputable def Stage.f (x : Stage) (bs : List Band) : ℝ :=
  (x.K : ℝ) * (5 / 2 ^ (32 + x.j / 4) + 1 / 2 ^ 52 + (x.loss bs : ℝ) / 2 ^ x.c)

theorem S_next (j : ℕ) : S (j + 1) = S j + B j := by rw [S, B]
theorem R_next (j : ℕ) : R (j + 1) = R j + r j := by rw [R]

end Entry

/-- The analytic comparison (21) on the short schedule, before numerical rounding. -/
def EntryComparison (M : ℕ → ℝ) : Prop :=
  ∀ (x : Entry.Stage) (bs : List Entry.Band), x.At → x.Valid → Entry.Bands x x.l bs →
    |M (x.j + 2) - M (x.j + 1)| ≤ √(x.eSq bs) * √(M x.j) + x.f bs

end CollatzLocal.Five
end
