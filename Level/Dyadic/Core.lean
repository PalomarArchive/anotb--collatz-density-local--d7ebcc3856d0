module

public import Level.FixedTime.Count
public import CollatzPosDens.FourierDecay.ChPrimitiveDecay
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# Binary blocks for the Syracuse characteristic function

A word is read from left to right. Each bit divides the remaining
slope by two and a one also multiplies it by three.
-/

@[expose] public section
namespace CollatzLocal.Binary
open Finset CollatzPosDens.Level.FixedTime

def num : BWord → ℕ
  | [] => 0
  | false :: w => num w
  | true :: w => 2^w.length + 3*num w

def part (h j : ℕ) : Finset BWord :=
  (allWords h).filter fun w => ones w = j

end CollatzLocal.Binary
end
