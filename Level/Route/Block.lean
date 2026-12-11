module

public import Level.Route.Defs

/-! # Reconstruction from a descending list of remaining binary lengths -/

@[expose] public section

open Finset
open CollatzPosDens.Level.DesignP

namespace Route

/-- After removing the first inverse letter, all later terms have a factor of three. -/
private def blockOffset (s : ℕ) (u : ℕ → ℕ) : ℤ :=
  ∑ j ∈ range s, (3 : ℤ) ^ j * 2 ^ u (j + 1)

private theorem blockOffset_step (s : ℕ) (u : ℕ → ℕ) :
    blockOffset (s + 1) u =
      2 ^ u 1 + 3 * blockOffset s (fun j => u (j + 1)) := by
  unfold blockOffset
  rw [sum_range_succ', pow_zero, one_mul, add_comm, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [pow_succ', mul_assoc]

/-- The consecutive differences of the remaining lengths are the exact valuations. -/
private theorem blockAux (s : ℕ) (u : ℕ → ℕ) {a : ℕ} {v : ℤ}
    (ha : Odd a) (hend : u s = 0) (hdec : ∀ j < s, u (j + 1) < u j)
    (he : (2 : ℤ) ^ u 0 * a - blockOffset s u = 3 ^ s * v) :
    ∃ t : ℕ, (t : ℤ) = v ∧ Odd t ∧ collatzAccel^[s] t = a ∧
      2 ^ u 0 * a ≤ 4 ^ s * t ∧ t ≤ 2 ^ u 0 * a := by
  induction s generalizing u a with
  | zero =>
      refine ⟨a, ?_, ha, rfl, ?_, ?_⟩
      · simpa [blockOffset, hend] using he
      · simp [hend]
      · simp [hend]
  | succ s ih =>
      let d := u 0 - u 1
      have hlt : u 1 < u 0 := hdec 0 (Nat.succ_pos _)
      have hd : 1 ≤ d := Nat.sub_pos_of_lt hlt
      have hsum : u 1 + d = u 0 := Nat.add_sub_cancel' hlt.le
      have hf : (2 : ℤ) ^ u 1 * (2 ^ d * a - 1) =
          3 * (3 ^ s * v + blockOffset s (fun j => u (j + 1))) := by
        rw [mul_sub, mul_one, ← mul_assoc, ← pow_add, hsum]
        rw [blockOffset_step, pow_succ' (3 : ℤ) s] at he
        linear_combination he
      have h3 : (3 : ℤ) ∣ 2 ^ d * a - 1 := by
        have hprod : (3 : ℤ) ∣ 2 ^ u 1 * (2 ^ d * a - 1) := ⟨_, hf⟩
        exact (Int.prime_three.dvd_or_dvd hprod).resolve_left (three_not_dvd_two_pow _)
      obtain ⟨y, hy, hyo⟩ := pred_of_dvd hd ha h3
      have hz : (2 : ℤ) ^ d * a - 1 = 3 * y := by
        have h := congrArg (Nat.cast : ℕ → ℤ) hy
        push_cast at h
        linarith only [h]
      rw [hz, mul_left_comm] at hf
      have hrec : (2 : ℤ) ^ u 1 * y - blockOffset s (fun j => u (j + 1)) =
          3 ^ s * v :=
        sub_eq_of_eq_add (mul_left_cancel₀ (by norm_num : (3 : ℤ) ≠ 0) hf)
      obtain ⟨t, ht, hto, hit, hlo, hhi⟩ :=
        ih (fun j => u (j + 1)) hyo hend (fun j hj => hdec (j + 1) (Nat.succ_lt_succ hj)) hrec
      have heq : 2 ^ u 0 * a = 2 ^ u 1 * (3 * y + 1) := by
        rw [hy, ← mul_assoc, ← pow_add, hsum]
      refine ⟨t, ht, hto, ?_, ?_, ?_⟩
      · rw [Function.iterate_succ_apply', hit]
        exact collatzAccel_of_eq ha hy
      · have hypos := hyo.pos
        calc
          2 ^ u 0 * a = 2 ^ u 1 * (3 * y + 1) := heq
          _ ≤ 2 ^ u 1 * (4 * y) := Nat.mul_le_mul_left _ (by omega)
          _ = 4 * (2 ^ u 1 * y) := by ring
          _ ≤ 4 * (4 ^ s * t) := Nat.mul_le_mul_left 4 hlo
          _ = 4 ^ (s + 1) * t := by rw [pow_succ', mul_assoc]
      · rw [heq]
        exact hhi.trans (Nat.mul_le_mul_left (2 ^ u 1) (by omega : y ≤ 3 * y + 1))

/-- A valid block with integral quotient gives a positive odd source at depth 62. -/
theorem block {n a : ℕ} (ha : Odd a) {b : ℕ → ℕ} (hb : Valid n b) {v : ℤ}
    (he : (2 : ℤ) ^ (4 * n) * a - H b = 3 ^ 62 * v) :
    ∃ t : ℕ, (t : ℤ) = v ∧ Odd t ∧ collatzAccel^[62] t = a ∧
      2^(4*n)*a ≤ 4^62*t ∧ t ≤ 2^(4*n)*a := by
  let u : ℕ → ℕ
    | 0 => 4 * n
    | j + 1 => if j < 61 then b j else 0
  have hmid (j : ℕ) (hj : j < 61) : u (j + 1) = b j := by simp [u, hj]
  have hend : u 62 = 0 := by simp [u]
  have hdec : ∀ j < 62, u (j + 1) < u j := by
    rintro (_ | j) hj
    · rw [hmid 0 (by decide)]
      exact hb.1
    · rw [hmid j (by omega)]
      by_cases h : j < 60
      · rw [hmid (j + 1) (by omega)]
        exact hb.2.2 j h
      · have : j = 60 := by omega
        subst j
        rw [hend]
        exact hb.2.1
  have hoff : blockOffset 62 u = H b := by
    have hterms : (∑ j ∈ range 61, (3 : ℤ) ^ j * 2 ^ u (j + 1)) =
        ∑ j ∈ range 61, (3 : ℤ) ^ j * 2 ^ b j := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [hmid j (mem_range.mp hj)]
    calc
      blockOffset 62 u = (∑ j ∈ range (60+1), (3 : ℤ) ^ j * 2 ^ b j) + 3^61 := by
        unfold blockOffset
        rw [sum_range_succ _ 61, hterms, hend, pow_zero, mul_one]
      _ = H b := by
        rw [sum_range_succ']
        simp only [H, tail, pow_zero, one_mul]
        rw [add_comm _ ((2 : ℤ) ^ b 0), add_assoc]
  apply blockAux 62 u ha hend hdec
  rw [hoff]
  exact he

end Route
