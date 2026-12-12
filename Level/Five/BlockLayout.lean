module

public import Level.Five.BlockLead

/-!
# Three marks per row

In row i the mark indices 3i, 3i+1, 3i+2 occupy slots 3, 2, 1.
Unused positions are filled just above the binary modulus. The same
construction covers a partially filled or entirely empty row.
-/

@[expose] public section
namespace FourRoute

open Finset
open Route.Moment (Marks)

def rowCost (D : ℕ) (z y t : ℤ) : ℤ := base D z y - Q * t

def ShortShift (m D : ℕ) (z y t : ℤ) : Prop :=
  IsShift D z y t ∧ 0 ≤ rowCost D z y t ∧ rowCost D z y t ≤ 40 * 2 ^ (m + 164)

private def slot (m j : ℕ) (f : ℕ → ℕ) (i k : ℕ) : ℕ :=
  if i * 3 + k < j then f (i * 3 + k) else m + k

private def entry (j : ℕ) (f : ℕ → ℕ) (u : ℕ) : ℤ :=
  if u < j then coeff u * 2 ^ f u else 0

private theorem slot_le {m j : ℕ} {f : ℕ → ℕ} (hf : ∀ u < j, f u < m)
    (i k : ℕ) : slot m j f i k ≤ m + k := by
  unfold slot
  split
  · next h => exact (hf _ h).le.trans (Nat.le_add_right _ _)
  · exact le_rfl

private theorem slot_inc {m j : ℕ} {f : ℕ → ℕ} (hf : ∀ u < j, f u < m)
    (hs : ∀ u v : ℕ, u < v → v < j → f u < f v) (i k : ℕ) :
    slot m j f i k < slot m j f i (k + 1) := by
  by_cases h : i * 3 + (k + 1) < j
  · unfold slot
    rw [ite_eq_left (by omega : i * 3 + k < j), ite_eq_left h]
    exact hs _ _ (by omega) h
  · refine (slot_le hf i k).trans_lt ?_
    unfold slot
    rw [ite_eq_right h]
    omega

private theorem slot_value (m j : ℕ) (f : ℕ → ℕ) (i k : ℕ) (hk : k < 3) :
    (3 : ℤ) ^ (3 - k) * 2 ^ slot m j f i k ≡
      entry j f (i * 3 + k) [ZMOD (2 : ℤ) ^ m] := by
  unfold slot entry
  by_cases h : i * 3 + k < j
  · rw [ite_eq_left h, ite_eq_left h, coeff, show (i * 3 + k) % 3 = k by omega]
  · rw [ite_eq_right h, ite_eq_right h, Int.modEq_zero_iff_dvd]
    exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _

private theorem row_value (m j : ℕ) (f : ℕ → ℕ) (i e : ℕ) (he : m ≤ e) :
    H (row e (slot m j f i 2) (slot m j f i 1) (slot m j f i 0)) ≡
      ∑ k ∈ range 3, entry j f (i * 3 + k) [ZMOD (2 : ℤ) ^ m] := by
  have hz : (2 : ℤ) ^ e ≡ 0 [ZMOD (2 : ℤ) ^ m] :=
    Int.modEq_zero_iff_dvd.mpr (pow_dvd_pow _ he)
  have ht := ((slot_value m j f i 2 (by decide)).add
    (slot_value m j f i 1 (by decide))).add (slot_value m j f i 0 (by decide))
  apply (hz.add ht).trans
  rw [zero_add, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_zero, zero_add]
  exact congrArg (fun q : ℤ => q % 2 ^ m) (by abel)

private theorem row_bound {a b c e N : ℕ} (he : e ≤ N)
    (ha : a < e) (hb : b < a) (hc : c < b) :
    0 ≤ H (row e a b c) ∧ H (row e a b c) ≤ 40 * 2 ^ N := by
  have hp (d : ℕ) (hd : d ≤ N) : (2 : ℤ) ^ d ≤ 2 ^ N :=
    pow_le_pow_right₀ (by norm_num) hd
  rw [row_H]
  refine ⟨by positivity, ?_⟩
  linarith only [hp e he, hp a (by omega), hp b (by omega), hp c (by omega)]

private theorem fill {m j D : ℕ} {z : ℤ} (hz : ¬ (3 : ℤ) ∣ z) (y : ℤ)
    (hD : m + 164 < D) {f : ℕ → ℕ} (hf : ∀ u < j, f u < m)
    (hs : ∀ u v : ℕ, u < v → v < j → f u < f v) (i : ℕ) :
    ∃ v : ℤ, ShortShift m D z y v ∧
      rowCost D z y v ≡ ∑ k ∈ range 3, entry j f (i * 3 + k) [ZMOD (2 : ℤ) ^ m] := by
  have h2 := slot_le hf i 2
  have h1 := slot_inc hf hs i 1
  have h0 := slot_inc hf hs i 0
  obtain ⟨e, v, he, hmax, hrow, hm⟩ := complete_row hz y h2 h1 h0 hD
  have hv : rowCost D z y v =
      H (row e (slot m j f i 2) (slot m j f i 1) (slot m j f i 0)) := by
    unfold rowCost
    rw [← hrow]
    abel
  refine ⟨v, ⟨hm, ?_⟩, ?_⟩
  · rw [hv]
    exact row_bound hmax (h2.trans_lt he) h1 h0
  · rw [hv]
    exact row_value m j f i e (by omega)

private theorem sum_rows (g : ℕ → ℤ) (L : ℕ) :
    (∑ i ∈ range L, ∑ k ∈ range 3, g (i * 3 + k)) =
      ∑ u ∈ range (L * 3), g u := by
  induction L with
  | zero => simp
  | succ L ih => rw [sum_range_succ, ih, Nat.succ_mul, sum_range_add]

private theorem sum_entries {j L : ℕ} (hj : j ≤ 3 * L) (f : ℕ → ℕ) :
    (∑ i ∈ range L, ∑ k ∈ range 3, entry j f (i * 3 + k)) =
      ∑ u ∈ range j, coeff u * 2 ^ f u := by
  rw [sum_rows]
  calc
    _ = ∑ u ∈ range j, entry j f u := by
      symm
      refine sum_subset (range_mono (by omega : j ≤ L * 3)) ?_
      intro u _ hu
      exact ite_eq_right (fun h : u < j => hu (mem_range.mpr h))
    _ = _ := sum_congr rfl fun u hu => ite_eq_left (mem_range.mp hu)

/-- The low bits of the total row cost reproduce the marked sum. -/
theorem layout {m j D L : ℕ} {z w : ℤ} (hz : ¬ (3 : ℤ) ∣ z) (y : ℤ)
    (hD : m + 164 < D) (hj : j ≤ 3 * L) (hw : Marks coeff m j w) :
    ∃ v : ℕ → ℤ, (∀ i < L, ShortShift m D z y (v i)) ∧
      (∑ i ∈ range L, rowCost D z y (v i)) ≡ w [ZMOD (2 : ℤ) ^ m] := by
  obtain ⟨f, hf, hs, rfl⟩ := hw
  choose v hv using fill hz y hD hf hs
  refine ⟨v, fun i _ => (hv i).1, ?_⟩
  rw [← sum_entries hj f, Int.modEq_iff_dvd, ← sum_sub_distrib]
  exact dvd_sum fun i _ => (hv i).2.dvd

end FourRoute
end
