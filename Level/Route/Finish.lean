module

public import Level.Route.Reach
public import Level.Advance.Window

/-!
# From deterministic unit routes to localized density

One final inverse letter gives all additive classes at the cost of one
ternary digit.  The remaining inequalities use only the height and depth
of the routes and the fixed-time row B census.
-/

@[expose] public section

open Finset CollatzPosDens.Level.FixedTime

namespace Route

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

private theorem size_aux {i q x : ℕ} (hi : 1 ≤ i) (hi' : i ≤ x) (hq : q ≤ x) :
    62 * i + 1 ≤ x * 2 ^ 7 ∧ 4 * i * (q + 62 * i) ≤ (x * x) * 2 ^ 22 := by
  constructor
  · omega
  · calc
      _ ≤ 4 * x * (x + 62 * x) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 4 hi')
          (Nat.add_le_add hq (Nat.mul_le_mul_left 62 hi'))
      _ = (x * x) * 252 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (by decide)

private theorem route_bounds {i q a : ℕ} (hi : 1 ≤ i) (hi' : i ≤ 2 ^ a)
    (hq : q ≤ 2 ^ a) :
    62 * i + 1 ≤ 2 ^ (a + 7) ∧ 4 * i * (q + 62 * i) ≤ 2 ^ (a + a + 22) := by
  rw [pow_add 2 a 7, pow_add 2 (a + a) 22, pow_add 2 a a]
  exact size_aux hi hi' hq

private theorem last_lower {M t i a : ℕ} (hi : 1 ≤ i) (ha : a < 100000)
    (hp : 2 ≤ 2 ^ a) (hM : 3 * M + 1 = 2 * t) (hl : 2 ^ (100000 * i) ≤ t) :
    2 ^ a < M := by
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
  · exact last_lower (a := 66176) hi (by decide) (Nat.le_self_pow (by decide) 2) hM hl
  · exact lt_of_lt_of_le (show M < t by omega)
      (hu.trans (Nat.pow_le_pow_right (by decide) hs.2))

/-- Transfer from the unit routing problem to the additive seed interface. -/
theorem seed_of_routes {q i : ℕ} (hq : q + 1 ≤ 2 ^ 65538)
    (hi : 1 ≤ i) (hi' : i ≤ 2 ^ 65538) (h : AllRoutes (q + 1) i) :
    FormAq q (2 ^ 131098) (2 ^ 65545) :=
  route_seed_aux (H := 2 ^ 131098) (R := 2 ^ 65545) hi h (route_bounds hi hi' hq)

private theorem clock_aux {x : ℕ} (hx : 1 ≤ x) :
    (3 * x + 2 : ℝ) ≤ ((x * 2 ^ 45 : ℕ) : ℝ) / 100000000 := by
  have hx' : (1 : ℝ) ≤ x := by exact_mod_cast hx
  push_cast
  linarith

private theorem height_aux {x y : ℕ} (hy : 212 ≤ y) (hxy : x ≤ y) :
    5 + x + y ≤ y * 2 ^ 2 ∧ 212 + 3 * y ≤ y * 2 ^ 2 := by
  constructor <;> omega

private theorem clock_bound (a : ℕ) :
    (3 * (2 ^ a : ℕ) + 2 : ℝ) ≤ ((2 ^ (a + 45) : ℕ) : ℝ) / 100000000 := by
  rw [pow_add 2 a 45]
  exact clock_aux Nat.one_le_two_pow

private theorem height_bound {a b : ℕ} (ha : 8 ≤ a) (hb : b ≤ a) :
    5 + 2 ^ b + 2 ^ a ≤ 2 ^ (a + 2) ∧ 212 + 3 * 2 ^ a ≤ 2 ^ (a + 2) := by
  rw [pow_add 2 a 2]
  exact height_aux ((show 212 ≤ 2 ^ 8 by decide).trans (Nat.pow_le_pow_right (by decide) ha))
    (Nat.pow_le_pow_right (by decide) hb)

private theorem rowB_bound {a : ℕ} (ha : 122 ≤ a) : rowB.q + 1 ≤ 2 ^ a :=
  (show rowB.q + 1 ≤ 2 ^ 122 by rw [rowB_q]; norm_num).trans
    (Nat.pow_le_pow_right (by decide) ha)

/-- A single routing depth suffices for both localized clocks, for every cutoff. -/
theorem finish {i : ℕ} (hi : 1 ≤ i) (hi' : i ≤ 2 ^ 65538)
    (h : AllRoutes (rowB.q + 1) i) (N : ℕ) :
    ⌊(1 / 2 ^ 2 ^ 131100 : ℚ) * N⌋₊ ≤
    #{n ∈ range N | N < 5 * n ∧ Odd n ∧
      ReachWithin collatz 1 n ⌊(10.42818 : ℝ) * Real.log n⌋₊ ∧
      ReachWithin collatzAccel 1 n ⌊(3.47606 : ℝ) * Real.log n⌋₊} := by
  have hq := rowB_bound (a := 65538) (by decide)
  have hc : rowB.aR 1 ≤ ((2 ^ 65590 : ℕ) : ℝ) + 1 := by
    have h0 : rowB.aR 1 ≤ ((2 ^ 352 : ℕ) : ℝ) + 1 := by
      exact_mod_cast mkRow_aR_one_le rowB_range
    exact h0.trans (add_le_add (Nat.cast_le.mpr
      (Nat.pow_le_pow_right (by decide) (by decide))) le_rfl)
  have hc' := clock_bound 65545
  have he := height_bound (a := 131098) (b := 65590) (by decide) (by decide)
  exact Sched.band_density_of_formAq (e := 131100) (c := 2 ^ 65590) rowB_good
    (seed_of_routes hq hi hi' h) hc hc' he.1 he.2 N

end Route
