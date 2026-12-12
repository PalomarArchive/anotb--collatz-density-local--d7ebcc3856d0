module

public import Level.Route.MDefs

/-!
# Four-letter inverse blocks

At input precision n + 4 the low five ternary digits form z. Fixing
the output digit y leaves an affine map on the remaining coordinate
modulo P n. Integer translations are retained until all carries have
been determined.
-/

@[expose] public section
namespace FourRoute

open Finset
open scoped Pointwise
open Route (P)
open Route.Moment (Marks)

def Q : ℤ := 243

def Valid (D : ℕ) (b : ℕ → ℕ) : Prop :=
  b 0 < D ∧ ∀ j < 3, b (j + 1) < b j

def tail (b : ℕ → ℕ) : ℤ :=
  3 * 2 ^ b 1 + 9 * 2 ^ b 2 + 27 * 2 ^ b 3

def H (b : ℕ → ℕ) : ℤ := 2 ^ b 0 + tail b

def base (D : ℕ) (z y : ℤ) : ℤ := 2 ^ D * z - 81 * y

def IsShift (D : ℕ) (z y v : ℤ) : Prop :=
  ∃ b : ℕ → ℕ, Valid D b ∧ base D z y - H b = Q * v

noncomputable def shifts (n D : ℕ) (z y : ℤ) : Finset (ZMod (P n)) := by
  classical
  exact univ.filter fun t => ∃ v : ℤ, IsShift D z y v ∧ (v : ZMod (P n)) = t

theorem mem_shifts {n D : ℕ} {z y : ℤ} {t : ZMod (P n)} :
    t ∈ shifts n D z y ↔ ∃ v : ℤ, IsShift D z y v ∧ (v : ZMod (P n)) = t := by
  classical
  simp [shifts]

theorem IsShift.mem {D : ℕ} {z y v : ℤ} (h : IsShift D z y v) (n : ℕ) :
    (v : ZMod (P n)) ∈ shifts n D z y :=
  mem_shifts.mpr ⟨v, h, rfl⟩

/-- The common low-to-high order of slots is 3, 2, 1 in each row. -/
def coeff (i : ℕ) : ℤ := 3 ^ (3 - i % 3)

def Hit (m r x y : ℕ) : Prop :=
  ∃ j ≤ r, ∃ w : ℤ, Marks coeff m j w ∧
    w ≡ -243 * ((y : ℤ) - x) [ZMOD (2 : ℤ) ^ m]

noncomputable def dest (m : ℕ) (X : Finset ℕ) (r : ℕ) : Finset ℕ := by
  classical
  exact (range (2 ^ m)).filter fun y => ∃ x ∈ X, Hit m r x y

def numRows (r : ℕ) : ℕ := (r + 2) / 3

def pay (r : ℕ) : ℕ := numRows r + 203

/-- A fixed translate realizes every move of the prescribed budget. -/
def Realizes (n m : ℕ) (T : Finset (ZMod (P n))) : Prop :=
  T.Nonempty ∧ ∀ r ≤ m, ∃ b : ZMod (P n), ∀ x y : ℕ,
    x < 2 ^ m → y < 2 ^ m → Hit m r x y →
    (y : ZMod (P n)) - x + b ∈ pay r • T

/-- A block can feed a previously reachable class. -/
def Link (n D : ℕ) (p r : ℤ → Prop) : Prop :=
  ∀ z y : ℤ, ¬ (3 : ℤ) ∣ z → ¬ (3 : ℤ) ∣ y →
    ∀ x t : ZMod (P n), t ∈ shifts n D z y →
      p (y + 3 * (((2 : ZMod (P n)) ^ D * x + t).val : ℤ)) →
        r (z + Q * (x.val : ℤ))

/-- A positive inverse path from u to v using r inverse letters and E doublings
in total, including the doublings incorporated in the letter exponents. -/
inductive Trace (u : ℕ) : ℕ → ℕ → ℕ → Prop
  | refl (hu : 0 < u) : Trace u u 0 0
  | doubles {v r E : ℕ} (p : Trace u v r E) (d : ℕ) :
      Trace u (2 ^ d * v) r (E + d)
  | letter {v r E d t : ℕ} (p : Trace u v r E) (hd : 1 ≤ d) (ht : Odd t)
      (he : 3 * t + 1 = 2 ^ d * v) : Trace u t (r + 1) (E + d)

end FourRoute
end
