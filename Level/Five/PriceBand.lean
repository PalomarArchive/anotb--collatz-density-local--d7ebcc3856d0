module

public import Level.Five.PriceCheck

/-!
# Repeated use of a single checked price

A band uses the same binary interval and price for every precision
between its endpoints. The real-valued iteration lemmas require only
the corresponding one-step estimates for the deficits.
-/

@[expose] public section

namespace FourRoute

open Finset Real
open scoped Pointwise
open Route (P loss)

/-- Endpoints a and b are in thousandths. Starting precision n increases
by four for each of the k blocks. The common duration is m + 371. -/
def PriceBand (a b n k m R L G : ℕ) : Prop :=
  0 < k ∧ 60000 ≤ n ∧ n + 4 * k ≤ 160000 ∧ m < 260000 ∧
  317 * (n + 4 * k) ≤ 200 * (m - 22) ∧ 0 < a ∧ a < b ∧
  PriceCheck a m R L G ∧ (b - a) * 1000000 ≤ k * G

instance (a b n k m R L G : ℕ) : Decidable (PriceBand a b n k m R L G) := by
  unfold PriceBand
  infer_instance

namespace PriceBand

variable {a b n k m R L G : ℕ}

theorem check (h : PriceBand a b n k m R L G) : PriceCheck a m R L G :=
  h.2.2.2.2.2.2.2.1

theorem precision (h : PriceBand a b n k m R L G) {u : ℕ}
    (hnu : n ≤ u) (huk : u ≤ n + 4 * k) :
    60000 ≤ u ∧ u ≤ 160000 ∧ m < 260000 ∧ 317 * u ≤ 200 * (m - 22) := by
  obtain ⟨_, hn, hk, hm, hmk, _⟩ := h
  exact ⟨hn.trans hnu, huk.trans hk, hm, (Nat.mul_le_mul_left _ huk).trans hmk⟩

/-- Each block in a band can use the same increment, for either sign. -/
theorem drop (h : PriceBand a b n k m R L G) {u : ℕ}
    (hnu : n ≤ u) (huk : u ≤ n + 4 * k)
    {T A : Finset (ZMod (P u))} (hr : Realizes u m T ∨ Realizes u m (-T))
    (ha : A.Nonempty) (hd : (a : ℝ) / 1000 ≤ loss u A.card) :
    loss u (A + T).card + (G : ℝ) / 1000000000 < loss u A.card := by
  obtain ⟨hn, _, _, hm⟩ := h.precision hnu huk
  exact h.check.drop hn hm hr ha hd

theorem increment (h : PriceBand a b n k m R L G) :
    (b : ℝ) / 1000 ≤ (a : ℝ) / 1000 + (k : ℝ) * ((G : ℝ) / 1000000000) := by
  obtain ⟨_, _, _, _, _, _, hab, _, hk⟩ := h
  have hh := (Nat.cast_le (α := ℝ)).mpr hk
  push_cast [Nat.cast_sub hab.le] at hh
  linarith only [hh]

/-- A nonincreasing deficit with a fixed drop above a reaches a after k steps. -/
theorem descend (h : PriceBand a b n k m R L G) {d : ℕ → ℝ}
    (h0 : d 0 ≤ (b : ℝ) / 1000)
    (hstep : ∀ i < k, d (i + 1) ≤ d i ∧
      ((a : ℝ) / 1000 ≤ d i → d (i + 1) + (G : ℝ) / 1000000000 ≤ d i)) :
    d k ≤ (a : ℝ) / 1000 := by
  have hi : ∀ i ≤ k, d i ≤ (a : ℝ) / 1000 ∨
      d i + (i : ℝ) * ((G : ℝ) / 1000000000) ≤ (b : ℝ) / 1000 := by
    intro i
    induction i with
    | zero =>
      intro _
      right
      simpa only [Nat.cast_zero, zero_mul, add_zero] using h0
    | succ i ih =>
      intro hik
      obtain ⟨hmono, hdrop⟩ := hstep i hik
      by_cases hlow : d i ≤ (a : ℝ) / 1000
      · exact Or.inl (hmono.trans hlow)
      right
      have hp := (ih (Nat.le_of_succ_le hik)).resolve_left hlow
      rw [Nat.cast_succ, add_mul, one_mul]
      linarith only [hp, hdrop (le_of_not_ge hlow)]
  rcases hi k le_rfl with ha | hb
  · exact ha
  · linarith only [hb, h.increment]

/-- Starting at a and gaining the fixed increment at each step reaches b. -/
theorem ascend (h : PriceBand a b n k m R L G) {d : ℕ → ℝ}
    (h0 : (a : ℝ) / 1000 ≤ d 0)
    (hstep : ∀ i < k, (a : ℝ) / 1000 ≤ d i → d i + (G : ℝ) / 1000000000 ≤ d (i + 1)) :
    (b : ℝ) / 1000 ≤ d k := by
  have hi : ∀ i ≤ k, (a : ℝ) / 1000 + (i : ℝ) * ((G : ℝ) / 1000000000) ≤ d i := by
    intro i
    induction i with
    | zero =>
      intro _
      simpa only [Nat.cast_zero, zero_mul, add_zero] using h0
    | succ i ih =>
      intro hik
      have hp := ih (Nat.le_of_succ_le hik)
      have hlow : (a : ℝ) / 1000 ≤ d i := by
        exact (le_add_of_nonneg_right (by positivity)).trans hp
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
      exact (add_le_add_left hp _).trans (hstep i hik hlow)
  exact h.increment.trans (hi k le_rfl)

end PriceBand

/-- At the turn, a deficit of at most 690 thousandths gives a strict majority. -/
theorem price_majority {n k : ℕ} (hk : 0 < k) (h : loss n k ≤ 690 / 1000) :
    P n < 2 * k := by
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  have hl : loss n k < log 2 := h.trans_lt (by linarith only [log_two_gt_d9])
  have hlt : (P n : ℝ) / k < 2 := lt_of_not_ge fun he =>
    hl.not_ge (log_le_log (by norm_num) he)
  exact_mod_cast (div_lt_iff₀ hkr).mp hlt

/-- The rest is either empty or has deficit strictly above 690 thousandths. -/
theorem price_turn {n k l : ℕ} (hk : 0 < k) (h : loss n k ≤ 690 / 1000)
    (hkl : k + l ≤ P n) : l = 0 ∨ 690 / 1000 < loss n l := by
  rcases eq_zero_or_pos l with hl | hl
  · exact Or.inl hl
  right
  by_contra! he
  have hu := price_majority hk h
  have hv := price_majority hl he
  omega

end FourRoute
end
