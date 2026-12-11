module

public import Level.Route.Defs

/-! # Exact correction by the last two free exponents -/

@[expose] public section

namespace Route

open Finset
open scoped Pointwise

/-- The exponents in positions 1 through 58 are shared by both words. -/
private def correctionSlots (t e u v j : ℕ) : ℕ :=
  if j = 0 then e else if j ≤ 58 then t + 70 - j else if j = 59 then t + u else t + v

private theorem correctionValid {n t e u v : ℕ}
    (he : t + 70 < e) (hn : e < 4 * n) (hu : u ≤ 7) (hv : 0 < v) (hvu : v < u) :
    Valid n (correctionSlots t e u v) := by
  refine ⟨hn, ?_, ?_⟩
  · change 0 < t + v
    omega
  · intro j hj
    by_cases hz : j = 0
    · subst j
      change t + 70 - 1 < e
      omega
    by_cases hl : j < 58
    · have h₁ : j + 1 ≤ 58 := hl
      have h₂ : j ≤ 58 := hl.le
      simp only [correctionSlots, ite_eq_right (Nat.succ_ne_zero j), ite_eq_right hz,
        ite_eq_left h₁, ite_eq_left h₂]
      omega
    have hlast : j = 58 ∨ j = 59 := by omega
    rcases hlast with rfl | rfl
    · change t + u < t + 70 - 58
      omega
    · change t + v < t + u
      omega

private def correctionPrefix (t : ℕ) : ℤ :=
  ∑ j ∈ range 58, (3 : ℤ) ^ (j+1) * 2 ^ (t + 70 - (j+1))

private theorem correctionTail (t e u v : ℕ) :
    tail (correctionSlots t e u v) =
      correctionPrefix t + 3 ^ 59 * 2 ^ (t+u) + 3 ^ 60 * 2 ^ (t+v) + 3 ^ 61 := by
  have h : (∑ j ∈ range 58, (3 : ℤ) ^ (j+1) * 2 ^ correctionSlots t e u v (j+1)) =
      correctionPrefix t := by
    unfold correctionPrefix
    refine sum_congr rfl fun j hj => ?_
    have hj' : j + 1 ≤ 58 := mem_range.mp hj
    simp only [correctionSlots, Nat.succ_ne_zero, ite_false, hj', ite_true]
  unfold tail
  rw [sum_range_succ, sum_range_succ, h]
  rfl

private theorem correctionUnit {n : ℕ} {z : ℤ} (hz : ¬ (3 : ℤ) ∣ z)
    (y : ℤ) (b : ℕ → ℕ) : ¬ (3 : ℤ) ∣ base n z y - tail b := by
  have hd : (3 : ℤ) ∣ tail b := by
    unfold tail
    refine dvd_add (dvd_sum fun j _ => ?_) (dvd_pow_self 3 (by decide))
    exact (dvd_pow_self (3 : ℤ) (Nat.succ_ne_zero j)).mul_right _
  have hy : (3 : ℤ) ∣ 3 ^ 62 * y := (dvd_pow_self 3 (by decide)).mul_right _
  rw [dvd_sub_left hd, base, dvd_sub_left hy]
  intro h
  have h2 := Int.prime_three.dvd_of_dvd_pow ((Int.prime_three.dvd_or_dvd h).resolve_right hz)
  norm_num at h2

/-- Changing only the last two slots gives the desired power of two.
The common leading exponent enforces the prescribed output fiber. -/
theorem correct {n : ℕ} (hs : Size n) {z : ℤ} (hz : ¬ (3 : ℤ) ∣ z) (y : ℤ)
    (hl : ∀ (B : ℕ) (x : ℤ), ¬ (3 : ℤ) ∣ x →
      ∃ e : ℕ, B < e ∧ e ≤ B + period ∧ (2 : ℤ) ^ e ≡ x [ZMOD Q])
    (t : ℕ) (ht : t ≤ bits n + extra) :
    (2 : ZMod (P n)) ^ (t + 1) ∈ shifts n z y - shifts n z y := by
  obtain ⟨e, he, he', hc⟩ := hl (t + 70) (base n z y - tail (correctionSlots t 0 3 1))
    (correctionUnit hz y _)
  have hn : e < 4 * n := by
    have hsize := hs.1
    clear hs
    unfold bits width w extra at ht
    unfold period at he'
    omega
  obtain ⟨v, hv⟩ := Int.modEq_iff_dvd.mp hc
  have h₁ : base n z y - H (correctionSlots t e 3 1) = Q * v := by
    rw [← hv, H, correctionTail, correctionTail]
    change base n z y - (2 ^ e + _) = _
    ring
  have h₂ : base n z y - H (correctionSlots t e 7 4) = Q * (v - 2 ^ (t+1)) := by
    rw [mul_sub, ← h₁, H, H, correctionTail, correctionTail]
    change base n z y - (2 ^ e + _) = base n z y - (2 ^ e + _) - _
    simp only [Q, pow_add]
    ring
  refine Finset.mem_sub.mpr ⟨(v : ZMod (P n)), mem_shifts.mpr
    ⟨correctionSlots t e 3 1, v, correctionValid he hn (by decide) (by decide) (by decide),
      h₁, rfl⟩, ((v - 2 ^ (t+1) : ℤ) : ZMod (P n)), mem_shifts.mpr
    ⟨correctionSlots t e 7 4, v - 2 ^ (t+1),
      correctionValid he hn (by decide) (by decide) (by decide), h₂, rfl⟩, ?_⟩
  push_cast
  ring

end Route
