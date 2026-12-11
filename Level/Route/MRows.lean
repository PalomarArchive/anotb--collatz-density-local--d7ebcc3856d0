module

public import Level.Route.MLayout

/-! # Realizing an ordered sequence of binary marks in rows of sixty -/

@[expose] public section

namespace Route.Moment

open Finset

/-- Fill each row from slot 60 back to slot 1.  Unused slots stay above the
binary modulus, in strictly decreasing order. -/
private def slot (m j : ℕ) (f : ℕ → ℕ) (i k : ℕ) : ℕ :=
  if i * 60 + (60 - k) < j then f (i * 60 + (60 - k)) + 1 else m + (61 - k)

private theorem slot_bounds {m j : ℕ} {f : ℕ → ℕ} (hf : ∀ u < j, f u < m)
    (i k : ℕ) (hk : 1 ≤ k) (hu : k ≤ 60) :
    0 < slot m j f i k ∧ slot m j f i k ≤ m + 60 := by
  unfold slot
  split
  · rename_i h
    have := hf _ h
    omega
  · omega

private theorem slot_decr {m j : ℕ} {f : ℕ → ℕ} (hf : ∀ u < j, f u < m)
    (hs : ∀ u v : ℕ, u < v → v < j → f u < f v)
    (i k : ℕ) (hk : k < 60) :
    slot m j f i (k + 1) < slot m j f i k := by
  have hlt : i * 60 + (60 - (k + 1)) < i * 60 + (60 - k) := by omega
  unfold slot
  by_cases h : i * 60 + (60 - k) < j
  · rw [ite_eq_left (hlt.trans h), ite_eq_left h]
    exact Nat.succ_lt_succ (hs _ _ hlt h)
  · rw [ite_eq_right h]
    split
    · rename_i h'
      have := hf _ h'
      omega
    · omega

/-- Zero padding permits a final partially filled row. -/
private def entry (j : ℕ) (f : ℕ → ℕ) (u : ℕ) : ℤ :=
  if u < j then 6 * (coeff u * 2 ^ f u) else 0

private theorem slot_value (m j : ℕ) (f : ℕ → ℕ) (i k : ℕ) (hk : k < 60) :
    (3 : ℤ) ^ (k + 1) * 2 ^ slot m j f i (k + 1) ≡
      entry j f (i * 60 + (60 - 1 - k)) [ZMOD (2 : ℤ) ^ (m + 1)] := by
  unfold slot entry
  rw [show 60 - (k + 1) = 60 - 1 - k by omega]
  by_cases h : i * 60 + (60 - 1 - k) < j
  · have hc : coeff (i * 60 + (60 - 1 - k)) = 3 ^ k := by
      unfold coeff
      rw [show 59 - (i * 60 + (60 - 1 - k)) % 60 = k by omega]
    rw [ite_eq_left h, ite_eq_left h, hc]
    unfold Int.ModEq
    apply congrArg (fun x : ℤ => x % 2 ^ (m + 1))
    rw [pow_succ, pow_succ]
    ring
  · rw [ite_eq_right h, ite_eq_right h, Int.modEq_zero_iff_dvd]
    exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _

private theorem sum_congr_mod {n : ℕ} {x y : ℕ → ℤ} {p : ℤ}
    (h : ∀ i < n, x i ≡ y i [ZMOD p]) :
    (∑ i ∈ range n, x i) ≡ ∑ i ∈ range n, y i [ZMOD p] := by
  rw [Int.modEq_iff_dvd, ← sum_sub_distrib]
  exact dvd_sum fun i hi => (h i (mem_range.mp hi)).dvd

private theorem row_value (m j : ℕ) (f : ℕ → ℕ) (i : ℕ) :
    tail (slot m j f i) - 3 ^ 61 ≡
      ∑ k ∈ range 60, entry j f (i * 60 + k) [ZMOD (2 : ℤ) ^ (m + 1)] := by
  unfold tail
  rw [add_sub_cancel_right, ← sum_range_reflect (fun k => entry j f (i * 60 + k)) 60]
  exact sum_congr_mod (slot_value m j f i)

private theorem sum_rows (g : ℕ → ℤ) (s : ℕ) :
    (∑ i ∈ range s, ∑ k ∈ range 60, g (i * 60 + k)) =
      ∑ u ∈ range (s * 60), g u := by
  induction s with
  | zero => simp
  | succ s ih => rw [sum_range_succ, ih, Nat.succ_mul, sum_range_add]

private theorem sum_entries {j r : ℕ} (hjr : j ≤ r) (f : ℕ → ℕ) :
    (∑ i ∈ range (numRows r), ∑ k ∈ range 60, entry j f (i * 60 + k)) =
      6 * ∑ u ∈ range j, coeff u * 2 ^ f u := by
  have hlen : j ≤ numRows r * 60 := by unfold numRows; omega
  rw [sum_rows]
  calc
    _ = ∑ u ∈ range j, entry j f u := by
      symm
      refine sum_subset (range_mono hlen) ?_
      intro u _ hu
      exact ite_eq_right (fun h : u < j => hu (mem_range.mpr h))
    _ = _ := by
      rw [Finset.mul_sum]
      exact sum_congr rfl fun u hu => ite_eq_left (mem_range.mp hu)

/-- The padded rows have decreasing positive exponents and encode six times
the marked sum modulo the next power of two. -/
theorem layout : Layout := by
  intro m r j hjr w hw
  obtain ⟨f, hf, hs, rfl⟩ := hw
  refine ⟨slot m j f, ?_, ?_⟩
  · intro i _
    refine ⟨(slot_bounds hf i 1 le_rfl (by decide)).2,
      (slot_bounds hf i 60 (by decide) le_rfl).1,
      fun k _ hk => slot_decr hf hs i k hk, ?_⟩
    intro k hk
    exact (slot_bounds hf i (k + 1) (by omega) (by omega)).2
  · rw [← sum_entries hjr f]
    exact sum_congr_mod fun i _ => row_value m j f i

end Route.Moment
