module

public import Level.Five.Clock

/-!
# From terminal weights to the two-clock count

The total binary weight gives a lower bound on the cardinality of the
image of an injective source map. The height bound on the seed converts
this into the required rational floor. All powers in the floor comparison
are kept symbolic.
-/

@[expose] public section
namespace CollatzLocal.Five

open Finset

/-- Odd starts in the open band with both time bounds. -/
noncomputable def clockBand (N : ℕ) : Finset ℕ :=
  {n ∈ range N | N < 3 * n ∧ Odd n ∧
    ReachWithin collatz 1 n ⌊(10.42818 : ℝ) * Real.log n⌋₊ ∧
    ReachWithin collatzAccel 1 n ⌊(3.47606 : ℝ) * Real.log n⌋₊}

theorem clock_floor_cast (N M : ℕ) :
    ⌊(1 / 2 ^ M : ℚ) * N⌋₊ = ⌊(N : ℝ) / 2 ^ M⌋₊ := by
  have h : (((1 / 2 ^ M : ℚ) * N : ℚ) : ℝ) = N / (2 : ℝ) ^ M := by
    push_cast
    ring
  rw [← h, ← Int.floor_toNat, ← Int.floor_toNat, Rat.floor_cast]

/-- Only cutoffs at least the density denominator require constructing a family. -/
theorem clock_floor_of_large {N M L : ℕ}
    (h : (2 : ℝ) ^ M ≤ N → ⌊(1 / 2 ^ M : ℚ) * N⌋₊ ≤ L) :
    ⌊(1 / 2 ^ M : ℚ) * N⌋₊ ≤ L := by
  rcases lt_or_ge (N : ℝ) (2 ^ M) with hN | hN
  · rw [clock_floor_cast, Nat.floor_eq_zero.mpr ((div_lt_one (by positivity)).mpr hN)]
    exact Nat.zero_le _
  exact h hN

theorem clock_floor_le {N M H t L : ℕ} (ht : 0 < t)
    (htH : Real.logb 2 t ≤ H) (hM : 14 + H ≤ M)
    (hcount : (N : ℝ) / (2 ^ 14 * t) ≤ L) : ⌊(1 / 2 ^ M : ℚ) * N⌋₊ ≤ L := by
  have ht0 : (0 : ℝ) < t := by exact_mod_cast ht
  have hpow : (t : ℝ) ≤ 2 ^ H := by
    apply (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) ht0 (by positivity)).mp
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
    exact htH
  have hden : (2 : ℝ) ^ 14 * t ≤ 2 ^ M := by
    calc (2 : ℝ) ^ 14 * t ≤ 2 ^ 14 * 2 ^ H :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = 2 ^ (14 + H) := (pow_add _ _ _).symm
      _ ≤ 2 ^ M := pow_le_pow_right₀ (by norm_num) hM
  rw [clock_floor_cast]
  exact Nat.floor_le_of_le
    ((div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hden).trans hcount)

/-- A family of distinct starts with prefixes into one seed. -/
theorem clock_count_of_sources {N t r k : ℕ} {A : Finset ℕ}
    (hs : ClockSeed t r k) (hcount : (N : ℝ) / (2 ^ 14 * t) ≤ A.card)
    (hA : ∀ n ∈ A, N < 3 * n ∧ n < N ∧ ClockSource t r n) :
    ⌊(1 / 2 ^ 2 ^ 32 : ℚ) * N⌋₊ ≤ (clockBand N).card := by
  have hsub : A ⊆ clockBand N := by
    intro n hn
    obtain ⟨hl, hu, hsrc⟩ := hA n hn
    exact mem_filter.mpr ⟨mem_range.mpr hu, hl, hsrc.1, hsrc.reaches hs⟩
  have hh : Real.logb 2 t ≤ ((4225000000 : ℕ) : ℝ) := by
    norm_num
    exact hs.hi
  exact le_trans (clock_floor_le (M := 2 ^ 32) hs.odd.pos hh (by norm_num) hcount)
    (card_le_card hsub)

/-- The terminal multiplier and the offset place the start inside the open band. -/
theorem clock_source_band {N n t : ℕ} {w θ : ℝ} (ht : 8 ≤ t)
    (hw : 0 < w) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hid : (t : ℝ) = w * n + θ) (hl : 9 / 8 * (t : ℝ) < w * N)
    (hu : w * N ≤ 9 / 4 * t) : N < 3 * n ∧ n < N := by
  have ht8 : (8 : ℝ) ≤ t := by exact_mod_cast ht
  have h1 : (N : ℝ) < 3 * n := by
    apply (mul_lt_mul_iff_of_pos_left hw).mp
    linarith only [hid, hu, hθ1, ht8]
  have h2 : (n : ℝ) < N := by
    apply (mul_lt_mul_iff_of_pos_left hw).mp
    linarith only [hid, hl, hθ0, ht8]
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

theorem clock_mass {b m : ℝ} (hb : 1 / 400 ≤ b) (hm : 0.08 * b ≤ m) :
    1 / 5000 ≤ m := by linarith only [hb, hm]

/-- Total multiplier at least 1/5000 suffices when each multiplier
is at most 9t/(4N). -/
theorem clock_source_count {ι : Type*} {V : Finset ι} {src : ι → ℕ} {w : ι → ℝ}
    {N t : ℕ} (ht : 0 < t) (hinj : Set.InjOn src (V : Set ι))
    (hm : 1 / 5000 ≤ ∑ i ∈ V, w i)
    (hu : ∀ i ∈ V, w i * N ≤ 9 / 4 * t) :
    (N : ℝ) / (2 ^ 14 * t) ≤ (V.image src).card := by
  have hsum : (∑ i ∈ V, w i) * N ≤ (V.card : ℝ) * (9 / 4 * t) := by
    rw [Finset.sum_mul]
    simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hu
  rw [card_image_of_injOn hinj, div_le_iff₀ (by positivity)]
  linarith only [hsum, mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg N),
    mul_nonneg (Nat.cast_nonneg (V.card) : (0 : ℝ) ≤ _) (Nat.cast_nonneg t)]

/-- Count from a weighted family, before choosing a particular representation
of the terminal words. -/
theorem clock_count_of_weight {ι : Type*} {V : Finset ι} {src : ι → ℕ} {w : ι → ℝ}
    {N t r k : ℕ} (hs : ClockSeed t r k) (hinj : Set.InjOn src (V : Set ι))
    (hm : 1 / 5000 ≤ ∑ i ∈ V, w i)
    (hu : ∀ i ∈ V, w i * N ≤ 9 / 4 * t)
    (hV : ∀ i ∈ V, N < 3 * src i ∧ src i < N ∧ ClockSource t r (src i)) :
    ⌊(1 / 2 ^ 2 ^ 32 : ℚ) * N⌋₊ ≤ (clockBand N).card := by
  apply clock_count_of_sources hs (clock_source_count hs.odd.pos hinj hm hu)
  intro n hn
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hn
  exact hV i hi

end CollatzLocal.Five
end
