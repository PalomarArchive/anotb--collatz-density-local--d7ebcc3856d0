module

public import Level.Route.MDefs
public import Level.Advance.Window

/-!
# Localized density from the shorter routing depth

With one block per digit at precision `q = rowB.q + 1`, the seed
height exponent is at most `252 * q ^ 2`. The census needs only
the first two block lengths to bound its initial threshold.
-/

@[expose] public section

open Finset CollatzPosDens.Level.FixedTime

namespace Route.Moment

/-- An odd representative of the desired class gives a unit precursor
at one extra digit.  Lift the congruence and divide the numerator by three. -/
private theorem last_letter {q i : ℕ} (h : AllRoutes (q + 1) i)
    (y : ZMod (3 ^ q)) :
    ∃ t M : ℕ, Odd M ∧ 3 * M + 1 = 2 * t ∧
      2 ^ (100000 * i) ≤ t ∧ t ≤ 2 ^ (4 * i * (q + 1 + 62 * i)) ∧
      collatzAccel^[62 * i + 1] M = 1 ∧ (M : ZMod (3 ^ q)) = y := by
  obtain ⟨k, hk⟩ : Odd ((3 : ℤ) ^ q) := Odd.pow (by decide)
  let b : ℤ := y.val + ((y.val : ℤ) + 1) * k
  have hb : 2 * b + 1 = (y.val : ℤ) + 3 ^ q * ((y.val : ℤ) + 1) := by
    rw [hk]
    unfold b
    ring
  let a : ℤ := 3 * b + 2
  have ha : ¬ (3 : ℤ) ∣ a := by unfold a; omega
  obtain ⟨t, ht, hr, hm, hl, hu⟩ := h a ha 1 (by decide) (by simp)
  rw [mul_one] at hl hu
  rw [Int.modEq_iff_dvd, pow_succ] at hm
  obtain ⟨c, hc⟩ := hm
  let z : ℤ := (y.val : ℤ) + 1 - 2 * c
  have he : 2 * (t : ℤ) - 1 = 3 * ((y.val : ℤ) + 3 ^ q * z) := by
    unfold a at hc
    unfold z
    linear_combination -2 * hc + 3 * hb
  obtain ⟨M, hM, ho⟩ := CollatzPosDens.Level.DesignP.pred_of_dvd (d := 1)
    (by decide) ht ⟨(y.val : ℤ) + 3 ^ q * z, by simpa only [pow_one] using he⟩
  refine ⟨t, M, ho, by simpa only [pow_one] using hM, hl, hu, ?_, ?_⟩
  · rw [Function.iterate_succ_apply, CollatzPosDens.Level.DesignP.collatzAccel_of_eq ht hM, hr]
  · have hM' : 3 * (M : ℤ) + 1 = 2 * t := by exact_mod_cast (by simpa using hM :
        3 * M + 1 = 2 * t)
    have hval : (M : ℤ) = (y.val : ℤ) + 3 ^ q * z := by omega
    have hcast : ((M : ℤ) : ZMod (3 ^ q)) = ((y.val : ℤ) : ZMod (3 ^ q)) := by
      apply (ZMod.intCast_eq_intCast_iff _ _ _).mpr
      push_cast
      rw [Int.modEq_iff_dvd]
      exact ⟨-z, by rw [hval]; ring⟩
    rw [Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val] at hcast
    exact hcast

private theorem last_lower {M t i a : ℕ} (hi : 1 ≤ i) (ha : 1 ≤ a ∧ a < 100000)
    (hM : 3 * M + 1 = 2 * t) (hl : 2 ^ (100000 * i) ≤ t) :
    2 ^ a < M := by
  have hp : 2 ≤ 2 ^ a := Nat.le_self_pow (by omega) 2
  have ht : 2 ^ a * 2 ≤ t := by
    rw [← pow_succ]
    exact (Nat.pow_le_pow_right (by decide) (by omega)).trans hl
  generalize (2 : ℕ) ^ a = X at ht hp ⊢
  omega

/-- Keep the outer height power symbolic throughout the conversion to a seed. -/
private theorem route_seed_aux {q i H R : ℕ} (hi : 1 ≤ i) (h : AllRoutes (q + 1) i)
    (hs : 62 * i + 1 ≤ R ∧ 4 * i * (q + 1 + 62 * i) ≤ H) :
    FormAq q H R := by
  intro y
  obtain ⟨t, M, ho, hM, hl, hu, hr, hres⟩ := last_letter h y
  refine ⟨M, 62 * i + 1, ho, ?_, ?_, hs.1, hr, hres⟩
  · exact last_lower (a := 66176) hi (by decide) hM hl
  · exact lt_of_lt_of_le (show M < t by omega)
      (hu.trans (Nat.pow_le_pow_right (by decide) hs.2))

/-- Convert the common route depth to a seed in each additive class. -/
theorem seed_of_routes {q : ℕ} (h : AllRoutes (q + 1) (q + 1)) :
    FormAq q (252 * (q + 1) ^ 2) (62 * (q + 1) + 1) :=
  route_seed_aux (i := q + 1) (by omega) h ⟨le_rfl, le_of_eq (by ring)⟩

/-- The first two blocks of row B already give the smaller census threshold. -/
private theorem clock_bound : rowB.aR 1 ≤ ((2 ^ 192 : ℕ) : ℝ) + 1 := by
  have hS : rowB.S 1 ≤ 2 ^ 125 := by
    simp only [Sched.S, sumUpTo, rowB, mkRow, sum_range_succ, range_zero, sum_empty,
      rowBlocks, rowB_S0]
    norm_num
  have hS' : (rowB.S 1 : ℝ) ≤ 2 ^ 125 := by exact_mod_cast hS
  have hL3 : 0 ≤ L3 := Real.logb_nonneg (by norm_num) (by norm_num)
  have hd : (0 : ℝ) ≤ rowB.dminF 1 * L3 := by positivity
  rw [Sched.aR]
  push_cast
  linarith

/-- Simultaneous ordinary and accelerated clocks at the double exponent 253. -/
theorem finish (h : AllRoutes (rowB.q + 1) (rowB.q + 1)) (N : ℕ) :
    ⌊(1 / 2 ^ 2 ^ 253 : ℚ) * N⌋₊ ≤
    #{n ∈ range N | N < 5 * n ∧ Odd n ∧
      ReachWithin collatz 1 n ⌊(10.42818 : ℝ) * Real.log n⌋₊ ∧
      ReachWithin collatzAccel 1 n ⌊(3.47606 : ℝ) * Real.log n⌋₊} := by
  refine Sched.band_density_of_formAq (e := 253) (c := 2 ^ 192) rowB_good
    (seed_of_routes h) clock_bound ?_ ?_ ?_ N
  all_goals rw [rowB_q]; norm_num

end Route.Moment
