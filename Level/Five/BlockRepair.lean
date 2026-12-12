module

public import Level.Five.BlockCarry

/-!
# Implementing the carry with 203 translated blocks

One fixed low translation is chosen for each bit. Changing the last
two slots of a row adds exactly the corresponding power of two. A
common offset makes all signed carries fit in a single unsigned interval.
-/

@[expose] public section
namespace FourRoute

open Finset
open scoped Pointwise
open Route (P)

theorem SumShift.snoc {L D : ℕ} {z y v t : ℤ}
    (h : SumShift L D z y v) (ht : IsShift D z y t) : SumShift (L + 1) D z y (v + t) := by
  obtain ⟨f, hf, rfl⟩ := h
  refine ⟨fun i => if i = L then t else f i, ?_, ?_⟩
  · intro i hi
    change IsShift D z y (if i = L then t else f i)
    by_cases h : i = L
    · rwa [ite_eq_left h]
    · rw [ite_eq_right h]
      exact hf i (by omega)
  · rw [sum_range_succ, ite_eq_left rfl]
    exact congrArg (· + t) (sum_congr rfl fun i hi => ite_eq_right (mem_range.mp hi).ne)

theorem SumShift.add {L K D : ℕ} {z y v t : ℤ}
    (h : SumShift L D z y v) (h' : SumShift K D z y t) : SumShift (L + K) D z y (v + t) := by
  obtain ⟨f, hf, rfl⟩ := h'
  induction K with
  | zero => simpa using h
  | succ K ih =>
    rw [sum_range_succ, ← add_assoc v]
    exact (ih fun i hi => hf i (Nat.lt_succ_of_lt hi)).snoc (hf K K.lt_succ_self)

private theorem unsigned {m D : ℕ} {z : ℤ} (hz : ¬ (3 : ℤ) ∣ z) (y : ℤ)
    (k : ℕ) (hD : m + k + 168 ≤ D) :
    ∃ b : ℤ, ∀ c : ℤ, 0 ≤ c → c < 2 ^ k → SumShift k D z y (b + 2 ^ m * c) := by
  induction k with
  | zero =>
    refine ⟨0, ?_⟩
    intro c hc hlt
    rw [pow_zero] at hlt
    have hzero : c = 0 := by omega
    rw [hzero, mul_zero, add_zero]
    exact ⟨fun _ => 0, fun _ hi => (Nat.not_lt_zero _ hi).elim, by simp⟩
  | succ k ih =>
    obtain ⟨b, hb⟩ := ih (by omega)
    obtain ⟨v, hv, hv'⟩ := switch hz y (by omega : m + k + 168 < D)
    refine ⟨b + v, ?_⟩
    intro c hc hlt
    by_cases h : c < (2 : ℤ) ^ k
    · rw [add_right_comm]
      exact (hb c hc h).snoc hv
    have h0 : 0 ≤ c - 2 ^ k := sub_nonneg.mpr (le_of_not_gt h)
    have h1 : c - 2 ^ k < 2 ^ k := by rw [pow_succ] at hlt; omega
    have he : b + v + 2 ^ m * c =
        b + 2 ^ m * (c - 2 ^ k) + (v + 2 ^ (m + k)) := by rw [pow_add]; ring
    rw [he]
    exact (hb _ h0 h1).snoc hv'

theorem repairs {m D : ℕ} {z : ℤ} (hz : ¬ (3 : ℤ) ∣ z) (y : ℤ) (hD : m + 371 ≤ D) :
    ∃ b : ℤ, ∀ c : ℤ, |c| < 2 ^ 202 → SumShift 203 D z y (b + 2 ^ m * c) := by
  obtain ⟨b, hb⟩ := unsigned (m := m) hz y 203 (by omega : m + 203 + 168 ≤ D)
  refine ⟨b + 2 ^ m * 2 ^ 202, ?_⟩
  intro c hc
  obtain ⟨hl, hu⟩ := abs_lt.mp hc
  have h0 : 0 ≤ 2 ^ 202 + c := by omega
  have h1 : 2 ^ 202 + c < 2 ^ 203 := by omega
  rw [add_assoc, ← mul_add]
  exact hb _ h0 h1

/-- Each mark budget has a single common offset, with all witnesses still
over the integers. The integer difference is corrected exactly. -/
theorem realizes_int {m D : ℕ} (hm : m < 260000) (hD : m + 371 ≤ D)
    {z : ℤ} (hz : ¬ (3 : ℤ) ∣ z) (y : ℤ) :
    ∀ r ≤ m, ∃ b : ℤ, ∀ x x' : ℕ, x < 2 ^ m → x' < 2 ^ m → Hit m r x x' →
      SumShift (pay r) D z y ((x' : ℤ) - x + b) := by
  obtain ⟨d, hd⟩ := repairs hz y hD
  intro r hr
  have hL : numRows r + 1 < 2 ^ 38 := by unfold numRows; omega
  obtain ⟨b, _, hb⟩ := rows_carry (B := 38) hz y (by omega : m + 164 < D) hL
  refine ⟨b + d, ?_⟩
  intro x x' hx hx' hh
  obtain ⟨j, hj, hw⟩ := hh
  have hh' : Hit m (3 * numRows r) x x' := ⟨j, by unfold numRows; omega, hw⟩
  obtain ⟨v, c, hv, hc, hsmall⟩ := hb x x' hx hx' hh'
  rw [show (x' : ℤ) - x + (b + d) = v + (d + 2 ^ m * c) by rw [← hc]; ring]
  exact hv.add (hd c hsmall)

private theorem cast_move {n L D x x' : ℕ} {z y b : ℤ}
    (h : SumShift L D z y ((x' : ℤ) - x + b)) :
    (x' : ZMod (P n)) - x + (b : ZMod (P n)) ∈ L • shifts n D z y := by
  simpa only [Int.cast_add, Int.cast_sub, Int.cast_natCast] using h.mem n

-- The count stays symbolic in the passage from integers to the cyclic group.
private theorem cast_realizes {n m D : ℕ} {z y : ℤ}
    (hne : (shifts n D z y).Nonempty) (p : ℕ → ℕ) (hp : p = pay)
    (h : ∀ r ≤ m, ∃ b : ℤ, ∀ x x' : ℕ, x < 2 ^ m → x' < 2 ^ m → Hit m r x x' →
      SumShift (p r) D z y ((x' : ℤ) - x + b)) :
    Realizes n m (shifts n D z y) := by
  unfold Realizes
  rw [← hp]
  refine ⟨hne, ?_⟩
  intro r hr
  obtain ⟨b, hb⟩ := h r hr
  refine ⟨(b : ZMod (P n)), ?_⟩
  intro x x' hx hx' hh
  exact cast_move (hb x x' hx hx' hh)

/-- Equation (4) in the cyclic group of the remaining ternary coordinate. -/
theorem realizes_shifts {n m D : ℕ} (hm : m < 260000) (hD : m + 371 ≤ D)
    {z : ℤ} (hz : ¬ (3 : ℤ) ∣ z) (y : ℤ) : Realizes n m (shifts n D z y) := by
  obtain ⟨v, hv, _⟩ := switch hz y (by omega : 0 + 168 < D)
  exact cast_realizes ⟨_, hv.mem n⟩ pay rfl (realizes_int hm hD hz y)

/-- A single-row move after reduction to the cyclic coordinate. -/
theorem single_row_mod {n m D : ℕ} {z : ℤ} (hz : ¬ (3 : ℤ) ∣ z) (y : ℤ)
    (hD : m + 164 < D) :
    ∃ t0 ∈ shifts n D z y, ∀ x x' : ℕ, x < 2 ^ m → x' < 2 ^ m → Hit m 3 x x' →
      ∃ t ∈ shifts n D z y, ∃ c : ℤ,
        (x : ZMod (P n)) + t - t0 = x' + 2 ^ m * (c : ZMod (P n)) ∧ |c| < 2 ^ 170 := by
  obtain ⟨b, h0, hb⟩ := single_row hz y hD
  refine ⟨_, h0.mem n, ?_⟩
  intro x x' hx hx' hh
  obtain ⟨t, c, ht, he, hsmall⟩ := hb x x' hx hx' hh
  refine ⟨_, ht.mem n, c, ?_, hsmall⟩
  have he' := congrArg (fun a : ℤ => (a : ZMod (P n))) he
  push_cast at he'
  exact he'

end FourRoute
end
