module

public import Level.Five.MediumPriceDefs
public import Level.Five.SwapPriceRow

/-!
# Integer certificates for the medium skips

Only one binomial coefficient at each length is needed. The factorial
quotient evaluates it without Pascal recursion. The last inequality
combines the three rational prices before any rounding.
-/

@[expose] public section
namespace CollatzLocal.Five.Medium

def pivot (k : ℕ) : ℕ := 59 * k / 100

def start (u : ℕ) : ℕ := s₀ u - 3

def point (n j : ℕ) : ℕ :=
  (n.factorial / (j.factorial * (n - j).factorial)) * 41 ^ j * 40 ^ (n - j)

theorem point_eq {n j : ℕ} (hj : j ≤ n) : point n j = Swap.weight n j := by
  rw [point, Swap.weight, Nat.choose_eq_factorial_div_factorial hj]

def mainN (u k A E : ℕ) : ℕ :=
  6320 ^ d u * (81 ^ k * A * 3 * 2 ^ k +
    point k (pivot k) * 10000 * (6 * E * 3 ^ pivot k + 8 * 2 ^ k))

def mainD (u k : ℕ) : ℕ := 6437 ^ d u * 80 ^ k * 30000 * 2 ^ k

def highN (u n : ℕ) : ℕ := 364 * point n (start u)
def highD (n : ℕ) : ℕ := 41 * 80 ^ n

def lowN (u k : ℕ) : ℕ := 316 ^ d u * 3 ^ k
def lowD (u k : ℕ) : ℕ := 157 ^ d u * 4 ^ k

def Valid (u k n A E : ℕ) : Prop :=
  pivot k ≤ k ∧ start u ≤ n ∧
  80 * pivot k ≤ 123 * (k - pivot k + 1) ∧
  451 * (k - pivot k) ≤ 320 * (pivot k + 1) ∧
  287 * (n - start u) ≤ 200 * (start u + 1) ∧
  1000 * (mainN u k A E * highD n * lowD u k +
    mainD u k * highN u n * lowD u k + mainD u k * highD n * lowN u k) ≤
    995 * (mainD u k * highD n * lowD u k)

instance (u k n A E : ℕ) : Decidable (Valid u k n A E) := by unfold Valid; infer_instance

def test (off M A E u : ℕ) : Bool := decide (Valid u (u - off) (u - off + M) A E)

theorem valid_of_test {off M A E lo len u : ℕ}
    (h : Swap.checkRange (test off M A E) lo len = true)
    (hl : lo ≤ u) (hu : u < lo + len) : Valid u (u - off) (u - off + M) A E := by
  exact of_decide_eq_true (Swap.checkRange_sound h hl hu)

/-- Both rows at the overlapping boundary lengths are certified. -/
theorem valid63 {u : ℕ} (hl : 165 ≤ u) (hu : u ≤ 240) :
    Valid u (u - 55) (u - 55 + 63) 645 134 :=
  valid_of_test (lo := 165) (len := 76) (by decide +kernel) hl (by omega)

theorem valid126 {u : ℕ} (hl : 240 ≤ u) (hu : u ≤ 290) :
    Valid u (u - 117) (u - 117 + 126) 724 723 :=
  valid_of_test (lo := 240) (len := 51) (by decide +kernel) hl (by omega)

theorem valid158 {u : ℕ} (hl : 290 ≤ u) (hu : u ≤ 550) :
    Valid u (u - 148) (u - 148 + 158) 894 1509 :=
  valid_of_test (lo := 290) (len := 261) (by decide +kernel) hl (by omega)

end CollatzLocal.Five.Medium
end
