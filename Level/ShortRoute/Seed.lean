module

public import Level.ShortRoute.Encode
public import Level.ShortRoute.Moment
public import Level.ShortRoute.Iteration
public import Level.Advance.Window

/-! # An odd seed in every ternary class with a common accelerated clock -/

@[expose] public section
namespace ShortRoute

open CollatzPosDens.Level.FixedTime

theorem each (n : ℕ) (hn : Window n) : Each n := by
  intro z y hz
  have hg := grows hn (realizes hn (encodes layout hn hz y)
    (repairs (correct hn hz y leading))) liftBounds (costBound (lower Route.Moment.pair) upper)
  exact ⟨hg, grows_neg hg⟩

/-- The complete unit-class routing statement at precision q. -/
theorem routing {q : ℕ} (hq : 2 ^ 57 ≤ q) (hq' : q ≤ 2 ^ 58) :
    AllRoutes q (6 * q) :=
  all_at hq hq' (endpoints hq hq') stepBounds each
    (fun a _ => route_step hq a (@block))

/-- An odd representative of the desired class gives a unit precursor
at one extra digit.  Lift the congruence and divide the numerator by three. -/
private theorem last_letter {q i : ℕ} (h : AllRoutes (q + 1) i)
    (y : ZMod (3 ^ q)) :
    ∃ t M : ℕ, Odd M ∧ 3 * M + 1 = 2 * t ∧
      2 ^ (100000 * i) ≤ t ∧ t ≤ 2 ^ (4 * i * (q + 1 + 20 * i)) ∧
      collatzAccel^[20 * i + 1] M = 1 ∧ (M : ZMod (3 ^ q)) = y := by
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
    (hs : 20 * i + 1 ≤ R ∧ 4 * i * (q + 1 + 20 * i) ≤ H) :
    FormAq q H R := by
  intro y
  obtain ⟨t, M, ho, hM, hl, hu, hr, hres⟩ := last_letter h y
  refine ⟨M, 20 * i + 1, ho, ?_, ?_, hs.1, hr, hres⟩
  · exact last_lower (a := 66176) hi (by decide) hM hl
  · exact lt_of_lt_of_le (show M < t by omega)
      (hu.trans (Nat.pow_le_pow_right (by decide) hs.2))

/-- The last inverse letter uses one extra ternary digit. -/
theorem seed_of_routes {q : ℕ} (h : AllRoutes (q + 1) (6 * (q + 1))) :
    FormAq q (2904 * (q + 1) ^ 2) (120 * (q + 1) + 1) :=
  route_seed_aux (i := 6 * (q + 1)) (by omega) h
    ⟨le_of_eq (by ring), le_of_eq (by ring)⟩

/-- All-class seeds throughout the interval needed by the fixed-time schedule. -/
theorem formAq {q : ℕ} (hq : 2 ^ 57 ≤ q) (hq' : q ≤ 5 * 2 ^ 55) :
    FormAq q (2904 * (q + 1) ^ 2) (120 * (q + 1) + 1) :=
  seed_of_routes (routing (by omega) (by omega))

/-- Concrete conductor of the schedule with first block of length 2^58. -/
theorem seed :
    FormAq (9 * 2 ^ 54 + 3 * 2 ^ 29)
      (2904 * (9 * 2 ^ 54 + 3 * 2 ^ 29 + 1) ^ 2)
      (120 * (9 * 2 ^ 54 + 3 * 2 ^ 29 + 1) + 1) :=
  formAq (by norm_num) (by norm_num)

/-- Three numerical side conditions for the final census, uniformly in q. -/
theorem seed_bounds {q : ℕ} (hq' : q ≤ 5 * 2 ^ 55) :
    let H := 2904 * (q + 1) ^ 2
    let R := 120 * (q + 1) + 1
    let c : ℕ := 2 ^ 127
    (3 * (R : ℝ) + 2 ≤ c / 100000000) ∧
      5 + c + H ≤ 2 ^ 128 ∧ 212 + 3 * H ≤ 2 ^ 128 := by
  have hs : (q + 1) ^ 2 ≤ (5 * 2 ^ 55 + 1) ^ 2 :=
    Nat.pow_le_pow_left (Nat.add_le_add_right hq' 1) _
  dsimp only
  refine ⟨?_, by omega, by omega⟩
  have hqR : (q : ℝ) ≤ 5 * 2 ^ 55 := by exact_mod_cast hq'
  push_cast
  linarith only [hqR]

end ShortRoute
