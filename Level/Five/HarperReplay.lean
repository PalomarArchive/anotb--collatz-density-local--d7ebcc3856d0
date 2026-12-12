module

public import Level.Five.HarperData

/-!
# Integer certificate for the 166-bit polygon

On each interval with horizontal endpoints x and u, choose z = min(3x,u).
The tangent to the power at z is a single affine upper bound. Its tests at
both endpoints reduce to integer inequalities after taking the 125th power.
The replay advances the two binomial rows by the adjacent-coefficient ratio.
-/

@[expose] public section
namespace FourRoute.Harper

/-- Cleared endpoint condition for the tangent at z. -/
def Pass (x y z : ℕ) : Prop :=
  (113 * x + 12 * z) ^ 125 * (2 ^ 166) ^ 12 ≤ (125 * y) ^ 125 * z ^ 12

private def test (x y z : ℕ) : Bool :=
  decide ((113 * x + 12 * z) ^ 125 * (2 ^ 166) ^ 12 ≤ (125 * y) ^ 125 * z ^ 12)

private theorem test_spec (x y z : ℕ) : test x y z = true ↔ Pass x y z := by
  simp only [test, decide_eq_true_eq, Pass]

private def advance (i c : ℕ) : ℕ := c * (166 - i) / (i + 1)

private theorem advance_eq (i : ℕ) :
    advance i (Nat.choose 166 i) = Nat.choose 166 (i + 1) := by
  rw [advance, ← Nat.choose_succ_right_eq, Nat.mul_div_cancel _ (Nat.succ_pos i)]

private def replay : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _ => true
  | k + 1, i, x, c, y, d =>
    let z := min (3 * x) (x + c)
    test x y z && test (x + c) (y + d) z &&
      replay k (i + 1) (x + c) (advance i c) (y + d) (advance (i + 3) d)

/-- All 166 successive segments, starting at the first nonzero point. -/
private theorem checked : replay 166 1 1 166 762522 30507895 = true := by decide +kernel

private theorem replay_spec (k i : ℕ)
    (h : replay k i (ball 166 i) (Nat.choose 166 i)
        (ball 166 (i + 3)) (Nat.choose 166 (i + 3)) = true)
    (j : ℕ) (hj : 1 ≤ j) (lo : i ≤ j) (hi : j < i + k) :
    ∃ z : ℕ, 0 < z ∧ Pass (ball 166 j) (ball 166 (j + 3)) z ∧
      Pass (ball 166 (j + 1)) (ball 166 (j + 1 + 3)) z := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    rw [replay] at h
    simp only [Bool.and_eq_true, test_spec, advance_eq, ← ball_next,
      show i + 3 + 1 = i + 1 + 3 by omega] at h
    rcases lo.eq_or_lt with rfl | hlt
    · have h1 : 1 ≤ ball 166 i := (ball_one 166).symm.le.trans (ball_mono _ hj)
      have h2 : 0 < ball 166 (i + 1) := h1.trans (ball_mono 166 (Nat.le_succ i))
      exact ⟨min (3 * ball 166 i) (ball 166 (i + 1)),
        lt_min (Nat.mul_pos (by decide) h1) h2,
        h.1.1, h.1.2⟩
    · exact ih (i + 1) h.2 hlt (by omega)

/-- The same positive abscissa certifies both ends of each segment. -/
theorem segment_check {i : ℕ} (lo : 1 ≤ i) (hi : i ≤ 166) :
    ∃ z : ℕ, 0 < z ∧ Pass (ball 166 i) (ball 166 (i + 3)) z ∧
      Pass (ball 166 (i + 1)) (ball 166 (i + 1 + 3)) z := by
  have hx : Nat.choose 166 2 = 13695 :=
    (advance_eq 1).symm.trans (by rw [Nat.choose_one_right]; decide)
  have hy : Nat.choose 166 3 = 748660 := (advance_eq 2).symm.trans (by rw [hx]; decide)
  have hz : Nat.choose 166 4 = 30507895 := (advance_eq 3).symm.trans (by rw [hy]; decide)
  have hb : ball 166 4 = 762522 := by
    rw [ball_next 166 3, ball_next 166 2, ball_next 166 1, ball_one, Nat.choose_one_right, hx, hy]
  have h : replay 166 1 (ball 166 1) (Nat.choose 166 1)
      (ball 166 4) (Nat.choose 166 4) = true := by
    rw [ball_one, Nat.choose_one_right, hb, hz]
    exact checked
  exact replay_spec 166 1 h i lo lo (by omega)

end FourRoute.Harper
end
