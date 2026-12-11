module

public import Level.Route.Defs

/-! # Completing a row of the signed expansion -/

@[expose] public section
namespace Route
open Finset
open scoped Pointwise

def Slots (n : ℕ) (a : ℕ → ℕ) : Prop :=
  ∀ j < 60, (59 - j) * width n + 1 ≤ a (j + 1) ∧ a (j + 1) ≤ (60 - j) * width n

theorem Slots.max {n : ℕ} {a : ℕ → ℕ} (h : Slots n a) (j : ℕ) (hj : j < 60) :
    a (j + 1) ≤ bits n :=
  (h j hj).2.trans (Nat.mul_le_mul_right _ (Nat.sub_le 60 j))

theorem Slots.desc {n : ℕ} {a : ℕ → ℕ} (h : Slots n a) :
    ∀ j : ℕ, 1 ≤ j → j < 60 → a (j + 1) < a j := by
  rintro (_ | j) hj hj'
  · omega
  have h1 := (h j (by omega)).1
  have h2 := (h (j + 1) hj').2
  rw [show 60 - (j + 1) = 59 - j by omega] at h2
  omega

theorem pow_period_lt {n : ℕ} (hs : Size n) : bits n + period < 4 * n := by
  have hn := hs.1
  unfold bits width w period
  omega

/-- If we complete each row by an arbitrary sufficiently high leading power,
the specified low bits are unchanged. -/
theorem packed {n : ℕ} (hs : Size n) {z : ℤ} (_hz : ¬ (3 : ℤ) ∣ z) (y : ℤ)
    (hl : ∀ (b : ℕ → ℕ) (B : ℕ), b 1 ≤ B → 0 < b 60 →
      (∀ j : ℕ, 1 ≤ j → j < 60 → b (j + 1) < b j) → B + period < 4 * n →
      ∃ e : ℕ, B < e ∧ e ≤ B + period ∧ ∃ v : ℤ,
        base n z y - (2 ^ e + tail b) = Q * v ∧ (v : ZMod (P n)) ∈ shifts n z y)
    (hm : ∀ {e f : ℕ}, e ≤ bits n + period → f ≤ bits n + period →
      ∀ {a b : ℕ → ℕ}, (∀ j < 60, a (j + 1) ≤ bits n) → (∀ j < 60, b (j + 1) ≤ bits n) →
      |((2 : ℤ) ^ e + tail a) - (2 ^ f + tail b)| ≤ (2 : ℤ) ^ (bits n + period + 128))
    {a b : ℕ → ℕ} (ha : Slots n a) (hb : Slots n b) :
    ∃ v : ℤ, (v : ZMod (P n)) ∈ shifts n z y - shifts n z y ∧
      |Q * v| ≤ (2 : ℤ) ^ (bits n + period + 128) ∧
      (2 : ℤ) ^ (bits n + 1) ∣ Q * v - (tail a - tail b) := by
  have hlea : 1 ≤ a 60 := by simpa using (ha 59 (by decide)).1
  have hleb : 1 ≤ b 60 := by simpa using (hb 59 (by decide)).1
  obtain ⟨e, he, he', u, hu, hum⟩ := hl a (bits n) (ha.max 0 (by decide))
    hlea ha.desc (pow_period_lt hs)
  obtain ⟨f, hf, hf', v, hv, hvm⟩ := hl b (bits n) (hb.max 0 (by decide))
    hleb hb.desc (pow_period_lt hs)
  refine ⟨v - u, ?_, ?_, ?_⟩
  · rw [Int.cast_sub]
    exact Finset.sub_mem_sub hvm hum
  · rw [mul_sub, ← hv, ← hu, sub_sub_sub_cancel_left]
    exact hm he' hf' ha.max hb.max
  · rw [mul_sub, ← hv, ← hu, sub_sub_sub_cancel_left,
      show ((2 : ℤ) ^ e + tail a) - (2 ^ f + tail b) - (tail a - tail b) = 2 ^ e - 2 ^ f by ring]
    exact dvd_sub (pow_dvd_pow _ he) (pow_dvd_pow _ hf)

/-- The leading powers need not be identical. The high carry is exact. -/
theorem quotient {n : ℕ} {a b : ℕ → ℕ → ℕ} {x : ℤ}
    (h : (∑ i ∈ range (rows n), (tail (a i) - tail (b i))) ≡
      2 * (Q * x) [ZMOD (2 : ℤ) ^ (bits n + 1)]) (v : ℕ → ℤ)
    (hv : ∀ i < rows n, (2 : ℤ) ^ (bits n + 1) ∣ Q * v i - (tail (a i) - tail (b i))) :
    ∃ c : ℤ, (∑ i ∈ range (rows n), v i) - 2 * x = 2 ^ (bits n + 1) * c := by
  have hcop : IsCoprime ((2 : ℤ) ^ (bits n + 1)) Q := by
    unfold Q
    apply IsCoprime.pow
    exact ⟨ - 1, 1, by norm_num⟩
  apply hcop.dvd_of_dvd_mul_left
  have hh := dvd_sum (s := range (rows n)) (fun i hi => hv i (mem_range.mp hi))
  rw [sum_sub_distrib, ← mul_sum] at hh
  rw [mul_sub, show Q * (2 * x) = 2 * (Q * x) by ring]
  exact (show _ from by
    have hsum := dvd_sub hh (Int.modEq_iff_dvd.mp h)
    rw [sub_sub_sub_cancel_right] at hsum
    exact hsum)

end Route
