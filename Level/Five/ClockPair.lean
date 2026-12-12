module

public import Level.Five.ClockLevel

/-!
# Counting terminal visits at a fixed parent length

A suffix of length at most 0.3 times the parent length adds less than
one eighth to the offset. Concatenation is injective on pairs with one
common parent length and preserves the product weight exactly.
-/

@[expose] public section
namespace CollatzLocal.Five

open Finset CollatzPosDens.Level.FixedTime

theorem clock_walk_append (u v : BWord) : Yv (u ++ v) = Yv u + Yv v := by
  simp only [Yv, List.length_append, ones_append, Nat.cast_add]
  ring

theorem clock_suffix_length {S ℓ : ℝ} {v : BWord} (hs : 2 ^ 28 ≤ S)
    (hℓ : ℓ ≤ 0.050 * S) (hhi : Yv v < ℓ + 1) (hd : (ones v : ℝ) ≤ 0.122 * S) :
    (v.length : ℝ) ≤ 0.3 * S := by
  have ha : L3 ≤ 1.585 := by
    have h := clockGamma_bounds.1
    unfold clockGamma at h
    linarith only [h]
  unfold Yv at hhi
  linarith only [hs, hhi, hℓ, hd, mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (ones v))]

theorem clock_suffix_offset {u v : BWord} {S : ℝ} (hs : 2 ^ 28 ≤ S)
    (hoff : (boff u : ℝ) ≤ 7 / 8) (hy : 0.202 * S ≤ Yv u) (hv : (v.length : ℝ) ≤ 0.3 * S) :
    (boff (u ++ v) : ℝ) ≤ 1 := by
  have h3 : L3 - 1 ≤ 0.585 := by
    have h := clockGamma_bounds.1
    unfold clockGamma at h
    linarith only [h]
  have hsmall : (L3 - 1) * v.length + 3 ≤ Yv u := by
    linarith only [hs, hy, hv, mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg v.length)]
  have hw : (0 : ℝ) ≤ bwt u := by exact_mod_cast (bwt_pos u).le
  have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hsmall
  have h32 : (2 : ℝ) ^ (L3 - 1) = 3 / 2 := by
    rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), L3,
      Real.rpow_logb (by norm_num) (by norm_num) (by norm_num), Real.rpow_one]
  rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
    h32, Real.rpow_natCast, show (2 : ℝ) ^ (3 : ℝ) = 8 by norm_num] at hpow
  have hm := mul_le_mul_of_nonneg_left hpow hw
  rw [clock_weight_identity] at hm
  have hb : (boff v : ℝ) ≤ (3 / 2 : ℝ) ^ v.length := by
    have h := (Rat.cast_le (K := ℝ)).mpr (boff_le v)
    push_cast at h
    linarith only [h]
  rw [boff_append]
  push_cast
  linarith only [hoff, hm, mul_le_mul_of_nonneg_left hb hw]

/-- Incoming binary prefix and a suffix visiting its assigned interval. -/
structure ClockVisit (N t S : ℕ) (u v : BWord) : Prop where
  len : u.length = S
  valid : BValid (t : ℚ) (u ++ v)
  last : v.getLast? = some true
  offset : (boff u : ℝ) ≤ 7 / 8
  walk : 0.202 * S ≤ Yv u
  size : (v.length : ℝ) ≤ 0.3 * S
  lo : clockLevel N t - Yv u ≤ Yv v
  hi : Yv v < clockLevel N t - Yv u + 1

theorem ClockVisit.word {N t S : ℕ} {u v : BWord} (h : ClockVisit N t S u v)
    (hs : (2 : ℝ) ^ 28 ≤ S) : ClockWord N t (u ++ v) := by
  have hv : v ≠ [] := by
    intro hnil
    have hlast := h.last
    rw [hnil] at hlast
    contradiction
  refine ⟨h.valid, ?_, clock_suffix_offset hs h.offset h.walk h.size, ?_, ?_⟩
  · rw [List.getLast?_append_of_ne_nil u hv]
    exact h.last
  · rw [clock_walk_append]
    linarith only [h.lo]
  · rw [clock_walk_append]
    linarith only [h.hi]

theorem clock_count_of_pairs {N t r k S : ℕ} {V : Finset (BWord × BWord)}
    (hs : ClockSeed t r k) (hN : 0 < N) (hS : (2 : ℝ) ^ 28 ≤ S)
    (hL : 0.21 * (S : ℝ) + 1 ≤ clockLevel N t)
    (hm : 1 / 5000 ≤ ∑ p ∈ V, (bwt p.1 : ℝ) * bwt p.2)
    (hV : ∀ p ∈ V, ClockVisit N t S p.1 p.2)
    (hbudget : ∀ p ∈ V, ∀ P : ℝ, 0.21 * S ≤ P → ClockBudget P (Real.logb 2 t) r
      (((ones p.1 : ℝ) - S / 2) + ((ones p.2 : ℝ) - p.2.length / 2))) :
    ⌊(1 / 2 ^ 2 ^ 32 : ℚ) * N⌋₊ ≤ (clockBand N).card := by
  let full : BWord × BWord → BWord := fun p => p.1 ++ p.2
  have hinj : Set.InjOn full (V : Set (BWord × BWord)) := by
    intro p hp q hq he
    have hlen := (hV p hp).len.trans (hV q hq).len.symm
    obtain ⟨h1, h2⟩ := List.append_inj (show p.1 ++ p.2 = q.1 ++ q.2 from he) hlen
    exact Prod.ext h1 h2
  refine clock_count_of_words (V := V.image full) hs hN hL ?_ ?_ ?_
  · rw [sum_image hinj]
    simpa only [full, bwt_append, Rat.cast_mul] using hm
  · intro w hw
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hw
    exact (hV p hp).word hS
  · intro w hw P hP
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hw
    have he : (ones (full p) : ℝ) - (full p).length / 2 =
        ((ones p.1 : ℝ) - S / 2) + ((ones p.2 : ℝ) - p.2.length / 2) := by
      simp only [full, List.length_append, (hV p hp).len, ones_append, Nat.cast_add]
      ring
    rw [he]
    exact hbudget p hp P hP

end CollatzLocal.Five
end
