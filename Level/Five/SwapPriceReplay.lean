module

public import Level.Five.SwapPriceRow

/-!
# Kernel checks of the scalar comparison

At fixed suffix length, the suffix numerator depends only on the clipped
residual depth. Splitting that natural number before evaluating A' lets
the kernel share the result for equal residuals.
-/

@[expose] public section

namespace CollatzLocal.Five.Swap

def suffixPrice (m : ℕ) : ℕ → ℕ
  | 0 => A' m 0
  | d + 1 => A' m (d + 1)

private theorem suffixPrice_eq (m : ℕ) : suffixPrice m = A' m := by
  funext d
  cases d <;> rfl

def test (m n : ℕ) : Bool := decide (m = suffix n ∧
  numerator m (n - m) (s0 n) (suffixPrice m) * 1000000000 ≤
    upper n * (160 ^ (n - m) * L m))

def Checked (lo hi : ℕ) : Prop :=
  ∀ n, lo ≤ n → n < hi →
    numerator (suffix n) (n - suffix n) (s0 n) (A' (suffix n)) * 1000000000 ≤
      upper n * (160 ^ (n - suffix n) * L (suffix n))

theorem run {m lo r : ℕ} (h : checkRange (test m) lo r = true) : Checked lo (lo + r) := by
  intro n hn hh
  have ht := checkRange_sound h hn hh
  rw [test, decide_eq_true_eq, suffixPrice_eq] at ht
  rw [← ht.1]
  exact ht.2

theorem Checked.append {i j k : ℕ} (h : Checked i j) (h' : Checked j k) : Checked i k := by
  intro n hn hh
  rcases lt_or_ge n j with hj | hj
  · exact h n hn hj
  · exact h' n hj hh

theorem small : Checked 2 10 := run (m := 2) (lo := 2) (r := 8) (by decide +kernel)

theorem medium : Checked 10 91 := run (m := 8) (lo := 10) (r := 81) (by decide +kernel)

theorem large : Checked 91 166 := run (m := 52) (lo := 91) (r := 75) (by decide +kernel)

/-- The three consecutive ranges contain 36, 3483 and 5775 outer summands. -/
theorem replay : Checked 2 166 := small.append (medium.append large)

end CollatzLocal.Five.Swap
end
