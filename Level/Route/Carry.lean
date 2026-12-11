module

public import Level.Route.Defs

/-! # Sums of differences and signed binary carries -/

@[expose] public section

namespace Route

open Finset
open scoped Pointwise

private theorem add_pairs {G : Type} [AddCommGroup G] [DecidableEq G]
    {S T : Finset G} {x y : G} (hx : x ∈ S - S) (hy : y ∈ T - T) :
    x + y ∈ (S + T) - (S + T) := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_sub.mp hx
  obtain ⟨c, hc, d, hd, rfl⟩ := Finset.mem_sub.mp hy
  rw [sub_add_sub_comm]
  exact Finset.sub_mem_sub (Finset.add_mem_add ha hc) (Finset.add_mem_add hb hd)

/-- Sum the positive and negative representatives of each difference separately. -/
theorem sum_pairs {G : Type} [AddCommGroup G] [DecidableEq G] (T : Finset G)
    {k : ℕ} (v : ℕ → G) (h : ∀ i < k, v i ∈ T - T) :
    (∑ i ∈ range k, v i) ∈ k • T - k • T := by
  induction k with
  | zero =>
    rw [range_zero, sum_empty, zero_nsmul]
    exact Finset.mem_sub.mpr ⟨0, zero_mem_zero, 0, zero_mem_zero, sub_zero _⟩
  | succ k ih =>
    rw [sum_range_succ, succ_nsmul]
    exact add_pairs (ih fun i hi => h i (Nat.lt_succ_of_lt hi)) (h k (Nat.lt_succ_self k))

/-- Each high bit uses one difference, including zero bits. -/
private theorem carry_nonneg {R : Type} [Ring R] [DecidableEq R] {T : Finset R}
    (z : R) (hz : (0 : R) ∈ T - T) {k : ℕ}
    (hp : ∀ i < k, z * (↑((2 : ℤ) ^ i) : R) ∈ T - T)
    {a : ℤ} (ha : 0 ≤ a) (hlt : a < (2 : ℤ) ^ k) :
    z * (a : R) ∈ k • T - k • T := by
  induction k generalizing a with
  | zero =>
    rw [pow_zero] at hlt
    have hzero : a = 0 := by omega
    rw [hzero, Int.cast_zero, mul_zero, zero_nsmul]
    exact Finset.mem_sub.mpr ⟨0, zero_mem_zero, 0, zero_mem_zero, sub_zero _⟩
  | succ k ih =>
    have prev : ∀ i < k, z * (↑((2 : ℤ) ^ i) : R) ∈ T - T :=
      fun i hi => hp i (Nat.lt_succ_of_lt hi)
    rw [succ_nsmul]
    by_cases h : a < (2 : ℤ) ^ k
    · simpa only [add_zero] using add_pairs (ih prev ha h) hz
    have hlo : 0 ≤ a - (2 : ℤ) ^ k := sub_nonneg.mpr (le_of_not_gt h)
    have hhi : a - (2 : ℤ) ^ k < (2 : ℤ) ^ k := by
      rw [pow_succ] at hlt
      omega
    have hh := add_pairs (ih prev hlo hhi) (hp k (Nat.lt_succ_self k))
    rw [Int.cast_sub, mul_sub, sub_add_cancel] at hh
    exact hh

private theorem carry_bounded {R : Type} [Ring R] [DecidableEq R] {T : Finset R}
    (b k : ℕ) (hp : ∀ t ≤ b + k, (2 : R) ^ (t + 1) ∈ T - T)
    {c : ℤ} (hc : |c| < (2 : ℤ) ^ k) :
    (2 : R) ^ (b + 1) * (c : R) ∈ k • T - k • T := by
  obtain ⟨x, hx, _⟩ := Finset.mem_sub.mp (hp 0 (Nat.zero_le _))
  have hz : (0 : R) ∈ T - T := by
    simpa only [sub_self] using Finset.sub_mem_sub hx hx
  have high : ∀ i < k, (2 : R) ^ (b + 1) * (↑((2 : ℤ) ^ i) : R) ∈ T - T := by
    intro i hi
    rw [Int.cast_pow, Int.cast_ofNat, ← pow_add, add_right_comm b 1 i]
    exact hp (b + i) (Nat.add_le_add_left hi.le _)
  obtain ⟨hlo, hhi⟩ := abs_lt.mp hc
  by_cases h : 0 ≤ c
  · exact carry_nonneg _ hz high h hhi
  have hneg := neg_lt_neg hlo
  rw [neg_neg] at hneg
  have hm := carry_nonneg _ hz high (neg_nonneg.mpr (le_of_not_ge h)) hneg
  rw [Int.cast_neg, mul_neg] at hm
  obtain ⟨a, ha, d, hd, hab⟩ := Finset.mem_sub.mp hm
  refine Finset.mem_sub.mpr ⟨d, hd, a, ha, ?_⟩
  rw [← neg_sub, hab, neg_neg]

/-- A variable number of high bits absorbs a signed carry below the corresponding power. -/
theorem carry_mod {n : ℕ} {T : Finset (ZMod (P n))} (k : ℕ)
    (hp : ∀ t ≤ bits n + k, (2 : ZMod (P n)) ^ (t + 1) ∈ T - T)
    {c : ℤ} (hc : |c| < (2 : ℤ) ^ k) :
    (2 : ZMod (P n)) ^ (bits n + 1) * (c : ZMod (P n)) ∈ k • T - k • T :=
  carry_bounded (R := ZMod (P n)) (T := T) (bits n) k hp hc

end Route
