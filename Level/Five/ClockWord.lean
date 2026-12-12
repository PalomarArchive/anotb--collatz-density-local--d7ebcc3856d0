module

public import Level.Five.ClockCount
public import Level.Five.ClockRanges

/-!
# Terminal binary words as a family of odd starts

The walk visits an interval of width one. Its position determines both
multiplier bounds. Validity gives integral sources, and parity together
with nonperiodicity gives injectivity even when lengths differ.
-/

@[expose] public section
namespace CollatzLocal.Five

open Finset CollatzPosDens.Level.FixedTime

/-- Target level for the full binary walk, with X = N/(9/4). -/
noncomputable def clockLevel (N t : ℕ) : ℝ := Real.logb 2 ((N : ℝ) / (9 / 4) / t)

/-- A completed valid word making a terminal visit. -/
structure ClockWord (N t : ℕ) (v : BWord) : Prop where
  valid : BValid (t : ℚ) v
  last : v.getLast? = some true
  offset : (boff v : ℝ) ≤ 1
  lo : clockLevel N t ≤ Yv v
  hi : Yv v < clockLevel N t + 1

def clockSrc (t : ℕ) (v : BWord) : ℕ := (bsrc v t).num.toNat

theorem clockSrc_eq {t : ℕ} (ht : 0 < t) {v : BWord} (hv : BValid (t : ℚ) v) :
    bsrc v (t : ℚ) = clockSrc t v := by
  have hpos := bsrc_pos_of_valid (n := (t : ℤ)) (v := v) (by omega) (by simpa using hv)
  push_cast at hpos
  have h0 : 0 ≤ (bsrc v t).num := (Rat.num_pos.mpr hpos).le
  unfold clockSrc
  rw [← (Rat.den_eq_one_iff _).mp hv]
  exact_mod_cast (Int.toNat_of_nonneg h0).symm

theorem clockSrc_injective {t r k : ℕ} (hs : ClockSeed t r k) {V : Finset BWord}
    (hV : ∀ v ∈ V, BValid (t : ℚ) v) : Set.InjOn (clockSrc t) (V : Set BWord) := by
  have ht2 : 2 < t := lt_of_lt_of_le (by norm_num) hs.large
  have hper := not_tPeriodic_of_collatzAccel hs.odd ht2 hs.accelerated
  intro u hu v hv he
  have h1 := clockSrc_eq hs.odd.pos (hV u hu)
  have h2 := clockSrc_eq hs.odd.pos (hV v hv)
  rw [he] at h1
  rcases lt_trichotomy u.length v.length with h | h | h
  · exact False.elim (hper (tPeriodic_of_bsrc_eq hs.odd.pos h h1 h2))
  · exact eq_of_bsrc_eq hs.odd.pos h h1 h2
  · exact False.elim (hper (tPeriodic_of_bsrc_eq hs.odd.pos h h2 h1))

theorem clock_weight_identity (v : BWord) : (bwt v : ℝ) * 2 ^ Yv v = 1 := by
  rw [two_rpow_Yv, bwt]
  push_cast
  field_simp

theorem ClockWord.weights {N t : ℕ} {v : BWord} (hv : ClockWord N t v)
    (hN : 0 < N) (ht : 0 < t) :
    9 / 8 * (t : ℝ) < (bwt v : ℝ) * N ∧ (bwt v : ℝ) * N ≤ 9 / 4 * t := by
  have hw : (0 : ℝ) < bwt v := by exact_mod_cast bwt_pos v
  have ht0 : (0 : ℝ) < t := by exact_mod_cast ht
  have hbase : (2 : ℝ) ^ clockLevel N t = (N : ℝ) / (9 / 4) / t :=
    Real.rpow_logb (by norm_num) (by norm_num) (by positivity)
  have lo := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hv.lo) hw.le
  have hi := mul_lt_mul_of_pos_left
    (Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hv.hi) hw
  rw [hbase, clock_weight_identity] at lo
  rw [clock_weight_identity, Real.rpow_add (by norm_num : (0 : ℝ) < 2), hbase,
    Real.rpow_one] at hi
  field_simp at lo hi
  constructor <;> linarith only [lo, hi]

/-- Transfer the visit and the excess bound to the two actual paths. -/
theorem ClockWord.source {N t r k : ℕ} {S : ℝ} {v : BWord} (hv : ClockWord N t v)
    (hs : ClockSeed t r k) (hN : 0 < N) (hL : 0.21 * S + 1 ≤ clockLevel N t)
    (hbudget : ∀ P : ℝ, 0.21 * S ≤ P → ClockBudget P (Real.logb 2 t) r
      ((ones v : ℝ) - v.length / 2)) :
    N < 3 * clockSrc t v ∧ clockSrc t v < N ∧ ClockSource t r (clockSrc t v) := by
  have hsrc := clockSrc_eq hs.odd.pos hv.valid
  have hodd := odd_of_bsrc hs.odd.pos hv.last hsrc
  have hθ : (0 : ℝ) ≤ boff v := by exact_mod_cast boff_nonneg v
  have hw : (0 : ℝ) < bwt v := by exact_mod_cast bwt_pos v
  have ha := affine_identity v (t : ℚ)
  rw [hsrc] at ha
  have he := congrArg (fun x : ℚ => (x : ℝ)) ha
  push_cast at he
  obtain ⟨hl, hu⟩ := hv.weights hN hs.odd.pos
  obtain ⟨h1, h2⟩ := clock_source_band hs.large hw hθ hv.offset he hl hu
  have hid : (clockSrc t v : ℝ) * 3 ^ ones v = (t - (boff v : ℝ)) * 2 ^ v.length := by
    rw [bwt] at he
    push_cast at he
    field_simp at he
    linarith only [he]
  have hlen := clock_length hodd.pos (le_trans (by norm_num) hs.large) hv.offset hid
  refine ⟨h1, h2, hodd, v.length, ones v, collatz_iterate_of_bsrc hs.odd.pos hsrc,
    collatzAccel_iterate_of_bsrc hs.odd hv.last hsrc, hlen, hbudget _ ?_⟩
  have hY := hL.trans hv.lo
  unfold Yv at hY
  linarith only [hY, hlen]

/-- The weighted count for any finite set of completed binary words. -/
theorem clock_count_of_words {N t r k : ℕ} {S : ℝ} {V : Finset BWord}
    (hs : ClockSeed t r k) (hN : 0 < N) (hL : 0.21 * S + 1 ≤ clockLevel N t)
    (hm : 1 / 5000 ≤ ∑ v ∈ V, (bwt v : ℝ)) (hV : ∀ v ∈ V, ClockWord N t v)
    (hbudget : ∀ v ∈ V, ∀ P : ℝ, 0.21 * S ≤ P → ClockBudget P (Real.logb 2 t) r
      ((ones v : ℝ) - v.length / 2)) :
    ⌊(1 / 2 ^ 2 ^ 32 : ℚ) * N⌋₊ ≤ (clockBand N).card :=
  clock_count_of_weight hs (clockSrc_injective hs fun v hv => (hV v hv).valid) hm
    (fun v hv => ((hV v hv).weights hN hs.odd.pos).2)
    (fun v hv => (hV v hv).source hs hN hL (hbudget v hv))

/-- The three ranges of the general height criterion. -/
theorem clock_count_of_ranges {N t r k : ℕ} {S : ℝ} {V : Finset BWord}
    (hs : ClockSeed t r k) (hN : 0 < N) (hL : 0.21 * S + 1 ≤ clockLevel N t)
    (hm : 1 / 5000 ≤ ∑ v ∈ V, (bwt v : ℝ)) (hV : ∀ v ∈ V, ClockWord N t v)
    (hr : ∀ v ∈ V, ClockRanges S ((ones v : ℝ) - v.length / 2)) :
    ⌊(1 / 2 ^ 2 ^ 32 : ℚ) * N⌋₊ ≤ (clockBand N).card :=
  clock_count_of_words hs hN hL hm hV fun v hv _ hP => (hr v hv).budget hs.lo hs.steps hP

end CollatzLocal.Five
end
