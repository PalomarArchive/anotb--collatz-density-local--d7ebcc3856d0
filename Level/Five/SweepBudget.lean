module

public import Level.Five.SweepTable
import Mathlib.Tactic.Ring

/-!
# Stopping an entropy sweep

The interval used in the proof has length M. Tracking M − 81 directly
absorbs the loss from the floor at every block. No estimate for a sum
of logarithmic errors is needed.
-/

@[expose] public section

namespace FourRoute.Sweep

private theorem cover {N r : ℕ} (h : 317 * N ≤ 200 * r) : 3 ^ N ≤ 2 ^ r := by
  apply le_of_pow_le_pow_left₀ (n := 200) (by decide) (by positivity)
  rw [← pow_mul, ← pow_mul, Nat.mul_comm N, pow_mul, Nat.mul_comm r]
  calc
    (3 ^ 200) ^ N ≤ (2 ^ 317) ^ N := Nat.pow_le_pow_left (by decide +kernel) N
    _ ≤ 2 ^ (200 * r) := by rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) h

private theorem next_lower {D M : ℕ} (hD : 830 ≤ D) (hM : 2 ^ 300 ≤ M) :
    2 ^ 300 ≤ 2 ^ D * (M / 81) := by
  have hm : 1 ≤ M / 81 := by omega
  calc
    _ ≤ 2 ^ D := Nat.pow_le_pow_right (by decide) (by omega)
    _ = 2 ^ D * 1 := (Nat.mul_one _).symm
    _ ≤ _ := Nat.mul_le_mul_left _ hm

private theorem retain {D M : ℕ} (hD : 830 ≤ D) (hM : 2 ^ 300 ≤ M) :
    2 ^ D * (M - 81) ≤ 81 * (2 ^ D * (M / 81) - 81) := by
  have ha : M - 81 + 1 ≤ 81 * (M / 81) := by omega
  have hb := Nat.mul_le_mul_left (2 ^ D) ha
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm (2 ^ D) 81] at hb
  have hc : 6561 ≤ 2 ^ D := calc
    _ ≤ 2 ^ 13 := by decide
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  omega

private theorem next_cover {m M r D : ℕ} (hD : 830 ≤ D) (hM : 2 ^ 300 ≤ M)
    (hc : 2 ^ 290 * 3 ^ (m + 4) ≤ 2 ^ r * (M - 81)) :
    2 ^ 290 * 3 ^ m ≤ 2 ^ (r - D) * (2 ^ D * (M / 81) - 81) := by
  have hr : 2 ^ r ≤ 2 ^ (r - D) * 2 ^ D := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  apply Nat.le_of_mul_le_mul_right _ (by decide : 0 < 81)
  calc
    _ = 2 ^ 290 * 3 ^ (m + 4) := by rw [pow_add, ← Nat.mul_assoc]; rfl
    _ ≤ _ := hc
    _ ≤ 2 ^ (r - D) * 2 ^ D * (M - 81) := Nat.mul_le_mul_right _ hr
    _ = 2 ^ (r - D) * (2 ^ D * (M - 81)) := Nat.mul_assoc _ _ _
    _ ≤ 2 ^ (r - D) * (81 * (2 ^ D * (M / 81) - 81)) :=
      Nat.mul_le_mul_left _ (retain hD hM)
    _ = _ := by rw [Nat.mul_comm 81, ← Nat.mul_assoc]

/-- States are indexed by precision, remaining cost, interval length,
deficit and entropy gained from the interval. -/
abbrev State := ℕ → ℕ → ℕ → ℝ → ℝ → Prop

/-- An active block chooses a single duration for the entire state. -/
def Extend (S : State) (q : ℕ) : Prop :=
  ∀ {k e M : ℕ} {u f : ℝ}, q < k → k + 4 < 10000000 → 2988 ≤ e → 2 ^ 300 ≤ M →
    S (k + 4) e M u f →
    ∃ (D : ℕ) (v g : ℝ), 830 ≤ D ∧ D ≤ 2988 ∧ S k (e - D) (2 ^ D * (M / 81)) v g ∧
      g + 500 / 9 * v ≤ f + 500 / 9 * u + 0.000011

/-- A full interval recovers the deficit of a law on the remaining
failure set. The available cost permits completion with cheap blocks. -/
def Terminal (S : State) (n b : ℕ) (d : ℝ) : Prop :=
  ∀ {k e M : ℕ} {v g : ℝ}, n + 4 * k < 10000000 → b + 18 * k ≤ e →
    2 ^ 290 * 3 ^ (n + 4 * k) ≤ M → S (n + 4 * k) e M v g →
    d ≤ v ∧ v - 0.000000001 ≤ g

private theorem trace {S : State} {n b q : ℕ} {d : ℝ}
    (hx : Extend S q) (ht : Terminal S n b d) (hn : q < n)
    {k e M r : ℕ} {u f : ℝ} (hk : n + 4 * k < 10000000)
    (hc : 2 ^ 290 * 3 ^ (n + 4 * k) ≤ 2 ^ r * (M - 81))
    (hr : r ≤ 830 * k) (hpad : b + 18 * k ≤ e)
    (he : 0 < r → b + 18 * k + r + 2988 ≤ e) (hm : 2 ^ 300 ≤ M)
    (hs : S (n + 4 * k) e M u f) :
    d + 500 / 9 * d - 0.000000001 ≤ f + 500 / 9 * u + 0.000011 * k := by
  induction k generalizing e M r u f with
  | zero =>
    have hz : r = 0 := by omega
    rw [hz, pow_zero, one_mul] at hc
    obtain ⟨hu, hf⟩ := ht hk hpad (hc.trans (Nat.sub_le M 81)) hs
    rw [Nat.cast_zero]
    linarith only [hu, hf]
  | succ k ih =>
    rcases Nat.eq_zero_or_pos r with hz | hpos
    · rw [hz, pow_zero, one_mul] at hc
      obtain ⟨hu, hf⟩ := ht hk hpad (hc.trans (Nat.sub_le M 81)) hs
      linarith only [hu, hf, Nat.cast_nonneg (α := ℝ) (k + 1)]
    have hroom := he hpos
    have hk' : n + 4 * (k + 1) = n + 4 * k + 4 := by omega
    rw [hk'] at hc hs
    obtain ⟨D, v, g, hD, hD', hs', hg⟩ :=
      hx (by omega) (by omega) (by omega) hm hs
    have h := ih (by omega) (next_cover hD hm hc) (by omega) (by omega)
      (by intro; omega) (next_lower hD hm) hs'
    rw [Nat.cast_succ]
    linarith only [hg, h]

/-- Start with a short auxiliary interval. Spend a duration of at least
317/200 per initial digit, then retain the lower bound through padding. -/
theorem budget {S : State} {n b q : ℕ} {d u f : ℝ}
    (hx : Extend S q) (ht : Terminal S n b d) (hn : q < n)
    (hN : after n < 10000000) (hf : f ≤ 208)
    (hs : S (after n) (b + duration n) (2 ^ 300) u f) :
    gain n d ≤ u := by
  let r := duration n - 2988 - 18 * blocks n
  obtain ⟨hr, hr'⟩ := time_bounds n
  have hl := (length_bounds n).1
  have hrb : r ≤ 830 * blocks n := by unfold r; omega
  have hc : 2 ^ 290 * 3 ^ (after n) ≤ 2 ^ r * (2 ^ 300 - 81) := by
    rw [Nat.mul_comm (2 ^ r)]
    exact Nat.mul_le_mul (by decide +kernel) (cover hr)
  have hpad : b + 18 * blocks n ≤ b + duration n := by unfold duration; omega
  have he : 0 < r → b + 18 * blocks n + r + 2988 ≤ b + duration n := by unfold r; omega
  have h := trace hx ht hn (k := blocks n) hN hc hrb hpad he le_rfl hs
  unfold gain
  linarith only [h, hf, Nat.cast_nonneg (α := ℝ) (blocks n)]

end FourRoute.Sweep
end
