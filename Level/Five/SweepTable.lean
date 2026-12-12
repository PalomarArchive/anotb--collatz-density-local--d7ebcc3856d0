module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Replaying the entropy calculation

Each step consumes four ternary digits per block. The halving count here
excludes the final inverse letter. We round the certified lower bounds
on the logarithmic deficit down to an integer number of millionths.
-/

@[expose] public section

namespace FourRoute.Sweep

/-- Maximum number of blocks in one pass. -/
def blocks (n : ℕ) : ℕ := (317 * n + 164731) / 164732

def after (n : ℕ) : ℕ := n + 4 * blocks n

def duration (n : ℕ) : ℕ := (317 * after n + 199) / 200 + 2988 + 18 * blocks n

noncomputable def gain (n : ℕ) (d : ℝ) : ℝ :=
  d + 9 / 500 * (d - 209 - 0.000020 * blocks n)

theorem length_bounds (n : ℕ) :
    317 * after n ≤ 200 * (830 * blocks n) ∧ 0 < blocks (n + 1) := by
  unfold after blocks
  omega

theorem time_bounds (n : ℕ) :
    317 * after n ≤ 200 * (duration n - 2988 - 18 * blocks n) ∧
    200 * (duration n - 2988 - 18 * blocks n) ≤ 317 * after n + 199 := by
  unfold duration
  omega

/-- Lower bounds may be weakened at each pass. -/
def Step (P : ℕ → ℕ → ℝ → Prop) : Prop :=
  ∀ {n e : ℕ} {d d' : ℝ}, 150553 ≤ n → after n < 10000000 →
    1500 ≤ d → d' ≤ gain n d → P n e d → P (after n) (e + duration n) d'

private def nextBound (n a : ℕ) : ℕ :=
  a + 9 * (a - (209000000 + 20 * blocks n)) / 500

private theorem round_le {n a : ℕ} (h : 209000000 + 20 * blocks n ≤ a) :
    (nextBound n a : ℝ) / 1000000 ≤ gain n (a / 1000000) := by
  let v := 9 * (a - (209000000 + 20 * blocks n))
  have he := Nat.div_mul_le_self v 500
  have ht : ((v / 500 : ℕ) : ℝ) * 500 ≤ (v : ℝ) := by exact_mod_cast he
  have hv : (v : ℝ) = 9 * ((a : ℝ) - (209000000 + 20 * blocks n)) := by
    unfold v
    push_cast [Nat.cast_sub h]
    rfl
  rw [hv] at ht
  rw [gain, show nextBound n a = a + v / 500 from rfl, Nat.cast_add]
  linarith only [ht]

private def replay : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, n, e, a =>
    decide (n = 5891325 ∧ e = 3752023968 ∧ a = 6521907728851)
  | k + 1, n, e, a =>
    decide (150553 ≤ n ∧ after n < 10000000 ∧ 1500000000 ≤ a ∧
      209000000 + 20 * blocks n ≤ a) &&
    replay k (after n) (e + duration n) (nextBound n a)

private theorem sound {P : ℕ → ℕ → ℝ → Prop} (hs : Step P) {k n e a : ℕ}
    (h : replay k n e a = true) (hp : P n e (a / 1000000)) :
    P 5891325 3752023968 (6521907728851 / 1000000) := by
  induction k generalizing n e a with
  | zero =>
    simp only [replay, decide_eq_true_eq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    simpa only [Nat.cast_ofNat] using hp
  | succ k ih =>
    simp only [replay, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hn, hN, ha, hcost⟩, hnext⟩ := h
    have ha' : 1500000000 ≤ (a : ℝ) := by exact_mod_cast ha
    exact ih hnext (hs hn hN (by linarith only [ha']) (round_le hcost) hp)

private theorem certificate : replay 478 150553 2533749312 1500000000 = true := by
  decide +kernel

theorem finish {P : ℕ → ℕ → ℝ → Prop} (hs : Step P) (hi : P 150553 2533749312 1500) :
    P 5891325 3752023968 (6521907728851 / 1000000) := by
  apply sound hs certificate
  norm_num
  exact hi

theorem above_full : (5891325 : ℝ) * 1.1 < 6521907728851 / 1000000 := by
  norm_num

end FourRoute.Sweep
end
