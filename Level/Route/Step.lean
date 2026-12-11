module

public import Level.Route.Reach

/-!
# Lifting one inverse block

The class supplied by the sumset argument is a residue modulo P.
We lift the input and the resulting shift separately. Both quotient
terms enter the endpoint as multiples of the old ternary modulus.
-/

@[expose] public section

namespace Route

open Finset

private theorem lift_block {n : ℕ} (hn : 1 ≤ n) {z y : ℤ} {u : ℕ}
    (x t : ZMod (P n)) (ht : t ∈ shifts n z y)
    (hu : (u : ℤ) ≡ z + Q * (x.val : ℤ) [ZMOD (3 : ℤ) ^ (n + 62)]) :
    ∃ (b : ℕ → ℕ) (v' : ℤ), Valid n b ∧
      (2 : ℤ) ^ (4 * n) * u - H b = 3 ^ 62 * v' ∧
      v' ≡ y + 3 * (((2 : ZMod (P n)) ^ (4 * n) * x + t).val : ℤ) [ZMOD (3 : ℤ) ^ n] := by
  obtain ⟨b, v, hb, he, hv⟩ := mem_shifts.mp ht
  obtain ⟨c, hc⟩ := Int.modEq_iff_add_fac.mp hu.symm
  let r := ((2 : ZMod (P n)) ^ (4 * n) * x + t).val
  have hr : ((r : ℤ) : ZMod (P n)) =
      (((2 : ℤ) ^ (4 * n) * x.val + v : ℤ) : ZMod (P n)) := by
    unfold r
    rw [Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_add, Int.cast_mul,
      Int.cast_pow, Int.cast_ofNat, Int.cast_natCast, ZMod.natCast_zmod_val, hv]
  obtain ⟨d, hd⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ (P n)).mp hr
  have hsum : (2 : ℤ) ^ (4 * n) * x.val + v = r + (P n : ℤ) * d := by
    rw [← hd]
    ring
  have hp : (3 : ℤ) ^ n = 3 * (P n : ℤ) := by
    unfold P
    push_cast
    rw [← pow_succ', Nat.sub_add_cancel hn]
  let k := d + (2 : ℤ) ^ (4 * n) * c
  refine ⟨b, y + 3 * (r : ℤ) + 3 ^ n * k, hb, ?_, ?_⟩
  · calc
      (2 : ℤ) ^ (4 * n) * u - H b =
          base n z y - H b + 3 ^ 62 * (y + 3 * (2 ^ (4 * n) * (x.val : ℤ) + v)
          + 3 ^ n * (2 ^ (4 * n) * c)) - Q * v := by
            rw [hc, pow_add (3 : ℤ) n 62]
            unfold base Q
            ring
      _ = _ := by
        rw [he, hsum, hp]
        unfold k
        ring
  · exact (Int.modEq_iff_add_fac.mpr ⟨k, rfl⟩).symm

private theorem block_growth {n u t : ℕ} (hn : 124 + 100000 ≤ 4 * n)
    (h : 2 ^ (4 * n) * u ≤ 4 ^ 62 * t) : 2 ^ 100000 * u ≤ t := by
  have h' : 2 ^ (124 + 100000) * u ≤ 4 ^ 62 * t :=
    (Nat.mul_le_mul_right u (Nat.pow_le_pow_right (by decide) hn)).trans h
  rw [pow_add, mul_assoc, show (2 : ℕ) ^ 124 = 4 ^ 62 by norm_num] at h'
  exact Nat.le_of_mul_le_mul_left h' (by positivity)

theorem route_step {q i : ℕ} (hq : 2 ^ 120 ≤ q) (a : ℤ)
    (hblock : ∀ {n u : ℕ}, Odd u → ∀ {b : ℕ → ℕ}, Valid n b → ∀ {v : ℤ},
      (2 : ℤ) ^ (4 * n) * u - H b = 3 ^ 62 * v →
      ∃ t : ℕ, (t : ℤ) = v ∧ Odd t ∧ collatzAccel^[62] t = u ∧
        2 ^ (4 * n) * u ≤ 4 ^ 62 * t ∧ t ≤ 2 ^ (4 * n) * u) :
    Link (q + 62 * i) (Routes q a i) (Routes q a (i + 1)) := by
  intro z y _ _ x s hs prev u ho hu
  let n := q + 62 * i
  have hn : 2 ^ 120 ≤ n := hq.trans (Nat.le_add_right _ _)
  have hstep : q + 62 * (i + 1) = n + 62 := by unfold n; omega
  rw [hstep] at hu
  obtain ⟨b, v, hb, he, hv⟩ := lift_block (n := n) (by omega) x s hs hu
  obtain ⟨t, ht, hodd, hT, hlo, hhi⟩ := hblock ho hb he
  rw [← ht] at hv
  obtain ⟨w, hw, hW, hres, hlow, hhigh⟩ := prev t hodd hv
  refine ⟨w, hw, ?_, hres, ?_, ?_⟩
  · rw [show 62 * (i + 1) = 62 + 62 * i by omega, Function.iterate_add_apply, hW, hT]
  · have htg : 2 ^ 100000 * u ≤ t := block_growth (n := n) (by omega) hlo
    rw [Nat.mul_succ, pow_add, mul_assoc]
    exact (Nat.mul_le_mul_left _ htg).trans hlow
  · calc
      w ≤ 2 ^ (4 * i * n) * t := hhigh
      _ ≤ 2 ^ (4 * i * n) * (2 ^ (4 * n) * u) := Nat.mul_le_mul_left _ hhi
      _ = 2 ^ (4 * (i + 1) * n) * u := by
        rw [← mul_assoc, ← pow_add, show 4 * i * n + 4 * n = 4 * (i + 1) * n by ring]
      _ ≤ 2 ^ (4 * (i + 1) * (q + 62 * (i + 1))) * u := by
        rw [hstep]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
          (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)))

end Route
