module

public import Level.Route.MDefs

/-!
# Realizing a move by adding its signed carry

The encoding fixes the baseline before the move is chosen. The correction
uses the same second baseline for every carry of either sign.
-/

@[expose] public section

namespace Route.Moment

open Finset
open scoped Pointwise

/-- Recover the missing low bit and cancel the odd ternary factor. -/
private theorem carry_dvd {m : ℕ} {s z a : ℤ}
    (hs : s ≡ (3 : ℤ) ^ 62 * z [ZMOD (2 : ℤ) ^ m])
    (ha : Q * a ≡ -6 * s [ZMOD (2 : ℤ) ^ (m + 1)]) :
    (2 : ℤ) ^ (m + 1) ∣ -2 * z - a := by
  have h := (hs.mul_left' (c := 2)).mul_left (-3)
  rw [← pow_succ', show -3 * (2 * s) = -6 * s by ring,
    show -3 * (2 * (3 ^ 62 * z)) = Q * (-2 * z) by unfold Q; ring] at h
  have hd := (ha.trans h).dvd
  rw [← mul_sub] at hd
  have hcop : IsCoprime ((2 : ℤ) ^ (m + 1)) Q := by
    unfold Q
    apply IsCoprime.pow
    exact ⟨-1, 1, by norm_num⟩
  exact hcop.dvd_of_dvd_mul_left hd

private theorem carry_scale (m p : ℕ) :
    (2 : ℤ) ^ 132 * 2 ^ (m + p + 200) < 2 ^ (m + 1) * 2 ^ (p + 1000000) := by
  rw [← pow_add, ← pow_add]
  exact pow_lt_pow_right₀ (by norm_num) (by omega)

/-- Count the two endpoint terms as two additional rows. -/
private theorem carry_small {n r x y : ℕ} {a c : ℤ} (hn : Window n) (hr : r ≤ bits n)
    (hx : x < 2 ^ bits n) (hy : y < 2 ^ bits n)
    (ha : |Q * a| ≤ (numRows r : ℤ) * 2 ^ (bits n + period + 200))
    (hc : -2 * ((y : ℤ) - x) - a = 2 ^ (bits n + 1) * c) :
    |c| < (2 : ℤ) ^ extra := by
  have hrows : (numRows r : ℤ) + 2 ≤ 2 ^ 132 := by
    have ht : numRows r + 2 ≤ 2 ^ 132 := by
      have hn' := hn.2
      unfold bits width Route.w at hr
      unfold numRows
      omega
    exact_mod_cast ht
  let B := (2 : ℤ) ^ (bits n + period + 200)
  have ha' : |a| ≤ (numRows r : ℤ) * B := by
    apply le_trans _ ha
    rw [abs_mul]
    exact le_mul_of_one_le_left (abs_nonneg _) (by unfold Q; norm_num)
  have hB : (2 : ℤ) ^ bits n ≤ B :=
    pow_le_pow_right₀ (by norm_num) ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  have hx' : (x : ℤ) < (2 : ℤ) ^ bits n := by exact_mod_cast hx
  have hy' : (y : ℤ) < (2 : ℤ) ^ bits n := by exact_mod_cast hy
  have hs : |-2 * ((y : ℤ) - x) - a| ≤ ((numRows r : ℤ) + 2) * B := by
    obtain ⟨hl, hu⟩ := abs_le.mp ha'
    rw [abs_le, add_mul]
    omega
  rw [hc, abs_mul, abs_of_pos (show (0 : ℤ) < 2 ^ (bits n + 1) by positivity)] at hs
  apply lt_of_mul_lt_mul_left _ (show (0 : ℤ) ≤ 2 ^ (bits n + 1) by positivity)
  exact lt_of_le_of_lt (hs.trans (mul_le_mul_of_nonneg_right hrows (by unfold B; positivity)))
    (carry_scale (bits n) period)

/-- Work at a variable correction length to avoid expanding the large sumset. -/
private theorem add_carry {n r x y : ℕ} {T : Finset (ZMod (P n))}
    {b v c : ℤ} {d : ZMod (P n)} (k : ℕ)
    (hv : (v : ZMod (P n)) ∈ numRows r • T)
    (hd : ∀ t : ℤ, |t| < (2 : ℤ) ^ k →
      d + (2 : ZMod (P n)) ^ (bits n + 1) * (t : ZMod (P n)) ∈ (2 * k) • T)
    (hc : |c| < (2 : ℤ) ^ k)
    (he : -2 * ((y : ℤ) - x) - (v - b) = 2 ^ (bits n + 1) * c) :
    pt n y - pt n x + ((b : ZMod (P n)) + d) ∈ (numRows r + 2 * k) • T := by
  have hz := congrArg (fun a : ℤ => (a : ZMod (P n))) he
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_neg, Int.cast_ofNat, Int.cast_natCast,
    Int.cast_pow] at hz
  rw [add_nsmul]
  refine Finset.mem_add.mpr ⟨_, hv, _, hd c hc, ?_⟩
  rw [← hz]
  unfold pt
  ring

-- Keep both counts symbolic while destructuring the existential witnesses.
private theorem realize_count {n : ℕ} {T : Finset (ZMod (P n))} (hn : Window n)
    (he : Encodes n T) (k : ℕ) (p : ℕ → ℕ) (hk : k = extra)
    (hp : ∀ r, p r = numRows r + 2 * k)
    (hr : ∃ d : ZMod (P n), ∀ c : ℤ, |c| < (2 : ℤ) ^ k →
      d + (2 : ZMod (P n)) ^ (bits n + 1) * (c : ZMod (P n)) ∈ (2 * k) • T) :
    T.Nonempty ∧ ∀ r ≤ bits n, ∃ b : ZMod (P n), ∀ x y : ℕ,
      x < 2 ^ bits n → y < 2 ^ bits n → Hit (bits n) r x y →
      pt n y - pt n x + b ∈ p r • T := by
  refine ⟨he.1, ?_⟩
  intro r hrows
  obtain ⟨b, hb⟩ := he.2 r hrows
  obtain ⟨d, hd⟩ := hr
  refine ⟨(b : ZMod (P n)) + d, ?_⟩
  intro x y hx hy hhit
  obtain ⟨j, hj, s, hmarks, hs⟩ := hhit
  obtain ⟨v, hv, hvmod, hvbound⟩ := hb j hj s hmarks
  obtain ⟨c, hc⟩ := carry_dvd hs hvmod
  have hsmall : |c| < (2 : ℤ) ^ k := by
    rw [hk]
    exact carry_small hn hrows hx hy hvbound hc
  rw [hp]
  exact add_carry (r := r) (b := b) (v := v) (c := c) k hv hd hsmall hc

/-- Every move lands in a single translate of the prescribed iterated sumset. -/
theorem realizes {n : ℕ} {T : Finset (ZMod (P n))} (hn : Window n)
    (he : Encodes n T) (hr : Repairs n T) : Realizes n T :=
  @realize_count n T hn he extra pay rfl (fun _ => rfl) hr

end Route.Moment
