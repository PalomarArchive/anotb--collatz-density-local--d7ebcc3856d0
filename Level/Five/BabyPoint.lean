module

public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Nat.Basic

/-!
# Integer certificates for the first marked Fourier bounds

Every complex entry has integer coordinates in units of 1/D, and an
integer upper bound for its norm in the same units. The update check
bounds the residual of a complex linear relation by four units.
-/

@[expose] public section

namespace CollatzLocal.Five.Baby

def D : ℕ := 100000000

structure Point where
  x : ℤ
  y : ℤ
  b : ℕ

def origin : Point := ⟨0, 0, 0⟩
def start : Point := ⟨D, 0, D⟩
def root : Point := ⟨99699294, 7749242, D⟩

def Inside (x y : ℤ) (b : ℕ) : Prop := x * x + y * y ≤ (b : ℤ) * b

instance (x y : ℤ) (b : ℕ) : Decidable (Inside x y b) := by
  unfold Inside
  infer_instance

def Point.Valid (p : Point) : Prop := Inside p.x p.y p.b ∧ p.b ≤ D

instance (p : Point) : Decidable p.Valid := by unfold Point.Valid; infer_instance

/-- The normalized residual is u + z v − n w. -/
def Residual (n : ℕ) (u z v w : Point) : Prop :=
  Inside (D * u.x + (z.x * v.x - z.y * v.y) - (n * D : ℕ) * w.x)
         (D * u.y + (z.x * v.y + z.y * v.x) - (n * D : ℕ) * w.y) (4 * D)

instance (n : ℕ) (u z v w : Point) : Decidable (Residual n u z v w) := by
  unfold Residual
  infer_instance

def checkTo (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n + 1 => checkTo f n && f n

theorem checkTo_sound {f : ℕ → Bool} {n i : ℕ} (h : checkTo f n = true) (hi : i < n) :
    f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [checkTo, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with he | he
    · exact he.symm ▸ h.2
    · exact ih h.1 he

end CollatzLocal.Five.Baby
end
