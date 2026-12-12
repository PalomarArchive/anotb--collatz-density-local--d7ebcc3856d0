module

public import Level.Route.MDefs

/-!
# Binary lifts of ternary sets at variable precision

Counting complete periods on both sides of the binary interval gives
relative errors below three ten-millionths once the interval contains
at least 2^22 periods.
-/

@[expose] public section

namespace FourRoute

open Finset
open Route (P)
open Route.Moment (volume)

/-- Take each natural representative modulo the ternary period. -/
def priceLifts (n m : ℕ) (A : Finset (ZMod (P n))) : Finset ℕ :=
  (range (2 ^ m)).filter fun x : ℕ => (x : ZMod (P n)) ∈ A

theorem price_periods {n m : ℕ} (hn : 60000 ≤ n) (hm : 317 * n ≤ 200 * (m - 22)) :
    4194304 * P n ≤ 2 ^ m := by
  have h317 : (3 : ℕ) ^ 200 ≤ 2 ^ 317 := by
    rw [show (317 : ℕ) = 160 + 157 by norm_num, pow_add]
    norm_num
  have hh : (P n) ^ 200 ≤ (2 ^ (m - 22)) ^ 200 := by
    calc
      (P n) ^ 200 = (3 ^ 200) ^ (n - 1) := by
        unfold P
        rw [← pow_mul, ← pow_mul, Nat.mul_comm (n - 1)]
      _ ≤ (2 ^ 317) ^ (n - 1) := Nat.pow_le_pow_left h317 _
      _ ≤ (2 ^ (m - 22)) ^ 200 := by
        rw [← pow_mul, ← pow_mul]
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hp : P n ≤ 2 ^ (m - 22) := by
    by_contra! h
    exact (not_lt_of_ge hh) (pow_lt_pow_left₀ h (by positivity) (by norm_num))
  calc
    4194304 * P n ≤ 4194304 * 2 ^ (m - 22) := Nat.mul_le_mul_left _ hp
    _ = (2 : ℕ) ^ 22 * 2 ^ (m - 22) := by norm_num
    _ = 2 ^ m := by rw [← pow_add, show 22 + (m - 22) = m by omega]

private lemma one_period (n : ℕ) (A : Finset (ZMod (P n))) :
    ((range (P n)).filter fun x : ℕ => (x : ZMod (P n)) ∈ A).card = A.card := by
  refine card_bij (fun x _ => (x : ZMod (P n))) (fun x hx => (mem_filter.mp hx).2) ?_ ?_
  · intro x hx y hy hxy
    have hv := congrArg ZMod.val hxy
    rwa [ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp hx).1),
      ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp hy).1)] at hv
  · intro z hz
    have hv : (z.val : ZMod (P n)) = z := ZMod.natCast_zmod_val z
    exact ⟨z.val, mem_filter.mpr ⟨mem_range.mpr z.val_lt, hv.symm ▸ hz⟩, hv⟩

private lemma whole_periods (n : ℕ) (A : Finset (ZMod (P n))) (k : ℕ) :
    ((range (k * P n)).filter fun x : ℕ => (x : ZMod (P n)) ∈ A).card = k * A.card := by
  have h := one_period n A
  rw [card_filter] at h ⊢
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, sum_range_add, ih, Nat.succ_mul]
    refine congrArg (k * A.card + ·) ?_
    let f : ZMod (P n) → ℕ := fun u => if u ∈ A then 1 else 0
    calc
      ∑ i ∈ range (P n), f ((k * P n + i : ℕ) : ZMod (P n)) =
          ∑ i ∈ range (P n), f (i : ℕ) := by
        refine sum_congr rfl fun i _ => congrArg f ?_
        simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add]
      _ = A.card := h

/-- Bracket the binary interval by the adjacent whole numbers of periods. -/
private lemma lift_count (n : ℕ) (A : Finset (ZMod (P n))) (D : ℕ)
    (hD : 4194304 * P n ≤ D) :
    let c := ((range D).filter fun x : ℕ => (x : ZMod (P n)) ∈ A).card
    9999997 * A.card * D ≤ c * (10000000 * P n) ∧
      c * (10000000 * P n) ≤ 10000003 * A.card * D := by
  intro c
  let k := D / P n
  have hk : k * P n ≤ D := Nat.div_mul_le_self _ _
  have hs : D ≤ (k + 1) * P n := by
    have hm := Nat.mod_lt D (NeZero.pos (P n))
    have he : k * P n + D % P n = D := Nat.div_add_mod' _ _
    rw [Nat.add_mul, one_mul]
    omega
  have hlow : k * A.card ≤ c := by
    rw [← whole_periods n A k]
    exact card_le_card (filter_subset_filter _ (range_mono hk))
  have hhigh : c ≤ (k + 1) * A.card := by
    rw [← whole_periods n A (k + 1)]
    exact card_le_card (filter_subset_filter _ (range_mono hs))
  have hl : 9999997 * D ≤ 10000000 * (k * P n) := by
    rw [Nat.add_mul, one_mul] at hs
    omega
  have hu : 10000000 * ((k + 1) * P n) ≤ 10000003 * D := by
    rw [Nat.add_mul, one_mul]
    omega
  constructor
  · calc
      9999997 * A.card * D = 9999997 * D * A.card := by ring
      _ ≤ 10000000 * (k * P n) * A.card := Nat.mul_le_mul_right _ hl
      _ = k * A.card * (10000000 * P n) := by ring
      _ ≤ c * (10000000 * P n) := Nat.mul_le_mul_right _ hlow
  · calc
      c * (10000000 * P n) ≤ (k + 1) * A.card * (10000000 * P n) := Nat.mul_le_mul_right _ hhigh
      _ = 10000000 * ((k + 1) * P n) * A.card := by ring
      _ ≤ 10000003 * D * A.card := Nat.mul_le_mul_right _ hu
      _ = 10000003 * A.card * D := by ring

theorem price_lift_bounds {n m : ℕ} (hn : 60000 ≤ n) (hm : 317 * n ≤ 200 * (m - 22))
    (A : Finset (ZMod (P n))) :
    0.9999997 * (A.card / (P n : ℝ)) ≤ volume m (priceLifts n m A) ∧
    volume m (priceLifts n m A) ≤ 1.0000003 * (A.card / (P n : ℝ)) := by
  obtain ⟨hl, hu⟩ := lift_count n A (2 ^ m) (price_periods hn hm)
  have hp : (0 : ℝ) < P n := by unfold P; positivity
  unfold volume priceLifts
  constructor
  · rw [show (0.9999997 : ℝ) = 9999997 / 10000000 by norm_num, div_mul_div_comm,
      div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast hl
  · rw [show (1.0000003 : ℝ) = 10000003 / 10000000 by norm_num, div_mul_div_comm,
      div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast hu

end FourRoute
end
