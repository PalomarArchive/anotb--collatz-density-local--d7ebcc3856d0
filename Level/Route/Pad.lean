module

public import Level.Route.Defs

/-!
# Equal-length signed digit lists

Splitting one power into two equal powers increases the number of terms by one.
Each sign receives a separately split copy of the same power, which cancels in
the integer difference.
-/

@[expose] public section

open Finset

namespace Route

private theorem split_padding (n k : ℕ) (hk : k ≤ n) :
    ∃ a : List ℕ, a.length = k + 1 ∧ (∀ i ∈ a, i ≤ n) ∧
      (a.map (fun i => (2 : ℤ) ^ i)).sum = 2 ^ n := by
  induction k generalizing n with
  | zero => exact ⟨[n], by simp, by simp, by simp⟩
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨a, hlen, hmem, hsum⟩ := ih n (by omega)
      refine ⟨n :: a, by simp [hlen], ?_, ?_⟩
      · intro i hi
        rcases List.mem_cons.mp hi with rfl | hm
        · exact Nat.le_succ _
        · exact (hmem _ hm).trans (Nat.le_succ _)
      · rw [List.map_cons, List.sum_cons, hsum, pow_succ, mul_two]

private theorem pad_one {u : ℕ} (hu : 100 ≤ u) (a : List ℕ)
    (ha : a.length ≤ 6 * (u / 5 + 1) + 10) (hi : ∀ i ∈ a, i < 4 * u) :
    ∃ c : List ℕ, c.length = 6 * (u / 5 + 1) + 12 ∧ (∀ i ∈ c, i < 4 * u) ∧
      (c.map (fun i => (2 : ℤ) ^ i)).sum =
        (a.map (fun i => (2 : ℤ) ^ i)).sum + 2 ^ (4 * u - 1) := by
  obtain ⟨p, hlen, hmem, hsum⟩ :=
    split_padding (4 * u - 1) (6 * (u / 5 + 1) + 11 - a.length) (by omega)
  refine ⟨a ++ p, ?_, ?_, ?_⟩
  · rw [List.length_append, hlen]
    omega
  · intro i hin
    rcases List.mem_append.mp hin with h | h
    · exact hi i h
    · have := hmem i h
      omega
  · rw [List.map_append, List.sum_append, hsum]

private theorem lookup_sum (a : List ℕ) :
    (∑ i ∈ range a.length, (2 : ℤ) ^ a.getD i 0) = (a.map (fun i => (2 : ℤ) ^ i)).sum := by
  induction a with
  | nil => simp
  | cons x xs ih =>
    rw [List.length_cons, sum_range_succ', List.map_cons, List.sum_cons]
    change (∑ i ∈ range xs.length, (2 : ℤ) ^ xs.getD i 0) + 2 ^ x = _
    rw [ih, add_comm]

private theorem lookup_mem (a : List ℕ) (i : ℕ) (hi : i < a.length) :
    a.getD i 0 ∈ a := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.getElem_mem hi

/-- Encode short signed binary lists as a fixed number of paired digits. -/
theorem digit_of_lists {u : ℕ} (hu : 100 ≤ u) {x : ℤ}
    (h : ∃ a b : List ℕ, a.length ≤ 6 * (u / 5 + 1) + 10 ∧
      b.length ≤ 6 * (u / 5 + 1) + 10 ∧ (∀ i ∈ a, i < 4 * u) ∧ (∀ i ∈ b, i < 4 * u) ∧
      ((a.map (fun i => (2 : ℤ) ^ i)).sum - (b.map (fun i => (2 : ℤ) ^ i)).sum) ≡
        x [ZMOD (2 : ℤ) ^ (4 * u)]) : Digit u x := by
  obtain ⟨a, b, ha, hb, hai, hbi, hz⟩ := h
  obtain ⟨c, hc, hci, hcs⟩ := pad_one hu a ha hai
  obtain ⟨d, hd, hdi, hds⟩ := pad_one hu b hb hbi
  refine ⟨fun i => c.getD i 0, fun i => d.getD i 0, ?_, ?_⟩
  · intro i hi
    exact ⟨hci _ (lookup_mem c i (by omega)), hdi _ (lookup_mem d i (by omega))⟩
  · have sc := lookup_sum c
    have sd := lookup_sum d
    rw [hc, hcs] at sc
    rw [hd, hds] at sd
    rw [sum_sub_distrib, sc, sd, add_sub_add_right_eq_sub]
    exact hz

end Route
