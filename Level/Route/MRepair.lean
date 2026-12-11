module

public import Level.Route.MDefs

/-! # A common translate for all signed binary carries -/

@[expose] public section

namespace Route.Moment

open Finset
open scoped Pointwise

/-- Choose the low representative of every bit difference for a common baseline.
A set bit replaces that representative by the high one. -/
private theorem unsigned {R : Type} [Ring R] [DecidableEq R] {T : Finset R}
    (z : R) {k : ℕ} (hp : ∀ i < k, z * (↑((2 : ℤ) ^ i) : R) ∈ T - T) :
    ∃ b : R, ∀ c : ℤ, 0 ≤ c → c < (2 : ℤ) ^ k → b + z * (c : R) ∈ k • T := by
  induction k with
  | zero =>
    refine ⟨0, ?_⟩
    intro c hc hlt
    rw [pow_zero] at hlt
    have hzero : c = 0 := by omega
    rw [hzero, Int.cast_zero, mul_zero, add_zero, zero_nsmul]
    exact Finset.zero_mem_zero
  | succ k ih =>
    obtain ⟨b, hb⟩ := ih (fun i hi => hp i (Nat.lt_succ_of_lt hi))
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.mem_sub.mp (hp k (Nat.lt_succ_self k))
    refine ⟨b + y, ?_⟩
    intro c hc hlt
    rw [succ_nsmul]
    by_cases h : c < (2 : ℤ) ^ k
    · rw [add_right_comm]
      exact Finset.add_mem_add (hb c hc h) hy
    have hlo : 0 ≤ c - (2 : ℤ) ^ k := sub_nonneg.mpr (le_of_not_gt h)
    have hhi : c - (2 : ℤ) ^ k < (2 : ℤ) ^ k := by
      rw [pow_succ] at hlt
      omega
    have hm := hb _ hlo hhi
    rw [Int.cast_sub, mul_sub, ← hxy] at hm
    rw [show b + y + z * (c : R) = b + (z * (c : R) - (x - y)) + x by abel]
    exact Finset.add_mem_add hm hx

/-- Reserve one copy of the bits for each sign. The unused copy contributes its
baseline, which is the same for every carry. -/
private theorem signed {R : Type} [Ring R] [DecidableEq R] {T : Finset R}
    (z : R) {k : ℕ} (hp : ∀ i < k, z * (↑((2 : ℤ) ^ i) : R) ∈ T - T) :
    ∃ b : R, ∀ c : ℤ, |c| < (2 : ℤ) ^ k → b + z * (c : R) ∈ (2 * k) • T := by
  have hn : ∀ i < k, -z * (↑((2 : ℤ) ^ i) : R) ∈ T - T := by
    intro i hi
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.mem_sub.mp (hp i hi)
    rw [neg_mul, ← hxy, neg_sub]
    exact Finset.sub_mem_sub hy hx
  obtain ⟨b, hb⟩ := unsigned z hp
  obtain ⟨d, hd⟩ := unsigned (-z) hn
  have hzero : (0 : ℤ) < 2 ^ k := by positivity
  have hb0 : b ∈ k • T := by simpa using hb 0 le_rfl hzero
  have hd0 : d ∈ k • T := by simpa using hd 0 le_rfl hzero
  refine ⟨b + d, ?_⟩
  intro c hc
  obtain ⟨hlo, hhi⟩ := abs_lt.mp hc
  rw [two_mul, add_nsmul]
  by_cases h : 0 ≤ c
  · rw [add_right_comm]
    exact Finset.add_mem_add (hb c h hhi) hd0
  have hneg := neg_lt_neg hlo
  rw [neg_neg] at hneg
  have hm := hd (-c) (neg_nonneg.mpr (le_of_not_ge h)) hneg
  rw [Int.cast_neg, neg_mul_neg] at hm
  rw [add_assoc]
  exact Finset.add_mem_add hb0 hm

private theorem repairs_mod {n : ℕ} {T : Finset (ZMod (P n))} (k : ℕ)
    (hp : ∀ t ≤ bits n + k, (2 : ZMod (P n)) ^ (t + 1) ∈ T - T) :
    ∃ b : ZMod (P n), ∀ c : ℤ, |c| < (2 : ℤ) ^ k →
      b + (2 : ZMod (P n)) ^ (bits n + 1) * (c : ZMod (P n)) ∈ (2 * k) • T := by
  apply signed
  intro i hi
  rw [Int.cast_pow, Int.cast_ofNat, ← pow_add, add_right_comm (bits n) 1 i]
  exact hp (bits n + i) (Nat.add_le_add_left hi.le _)

/-- A single translate of the signed carry interval fits in the reserved sumset. -/
theorem repairs {n : ℕ} {T : Finset (ZMod (P n))}
    (hp : ∀ t ≤ bits n + extra, (2 : ZMod (P n)) ^ (t + 1) ∈ T - T) :
    Repairs n T :=
  @repairs_mod n T extra hp

end Route.Moment
