module

public import Level.Five.LiftFiber

/-!
# Seeding the successful digit with one inverse letter

In digit two, the coordinate u corresponds to the target residue
1 + 2u modulo 3^q. This affine map is surjective. A target of
relative density at least 2⁻³⁰ among the units therefore gives
initial loss below 22.
-/

@[expose] public section

namespace FourRoute

open Finset Real
open Route (P fiber loss)

/-- Every prescribed residue is hit by the final inverse letter from digit two. -/
theorem start_count {q : ℕ} {G : ℕ → Prop} (S : Finset (ZMod (3 ^ q)))
    (hS : ∀ v : ℕ, Odd v → (v : ZMod (3 ^ q)) ∈ S → G v) :
    S.card ≤ (fiber (q + 1) (Can q G (q + 1) 0) 2).card := by
  let f : ZMod (P (q + 1)) → ZMod (3 ^ q) := fun u => 1 + 2 * (u.val : ZMod (3 ^ q))
  suffices hs : S ⊆ (fiber (q + 1) (Can q G (q + 1) 0) 2).image f from
    (card_le_card hs).trans card_image_le
  intro x hx
  let x' : ZMod (P (q + 1)) := x
  obtain ⟨u, hu⟩ := (scale_bijective (q + 1) 1).2 (x' - 1)
  change (2 : ZMod (P (q + 1))) ^ 1 * u = x' - 1 at hu
  rw [pow_one] at hu
  have hf : f u = x := by
    change 1 + 2 * (u.val : ZMod (P (q + 1))) = x'
    rw [ZMod.natCast_zmod_val, hu, add_sub_cancel]
  refine mem_image.mpr ⟨u, fiber_at.mpr ?_, hf⟩
  unfold Can
  rw [show q + 1 - q = 1 by omega]
  apply Trace.reaches_last (x := 1 + 2 * (u.val : ℤ)) G
  · rw [show 2 * (2 + 3 * (u.val : ℤ)) = 3 * (1 + 2 * u.val) + 1 by ring]
  intro v hv hm
  apply hS v hv
  have hcast : ((v : ℤ) : ZMod (3 ^ q)) =
      ((1 + 2 * (u.val : ℤ) : ℤ) : ZMod (3 ^ q)) := by
    apply (ZMod.intCast_eq_intCast_iff _ _ _).mpr
    push_cast
    exact hm
  have hv' : (v : ZMod (3 ^ q)) = f u := by
    unfold f
    simpa only [Int.cast_natCast, Int.cast_add, Int.cast_one, Int.cast_mul, Int.cast_ofNat]
      using hcast
  rwa [hv', hf]

private theorem start_loss {n k : ℕ} (hd : P n ≤ 2 ^ 31 * k) :
    0 < k ∧ loss n k ≤ 22 := by
  have hp : 0 < P n := by unfold P; positivity
  have hk : 0 < k := by
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he, mul_zero] at hd
    exact hp.not_ge hd
  refine ⟨hk, ?_⟩
  have h : (P n : ℝ) / k ≤ 2 ^ 31 := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < k)).2
    exact_mod_cast hd
  unfold loss
  refine (log_le_log (by positivity) h).trans ?_
  rw [log_pow]
  norm_num
  linarith only [log_two_lt_d9]

/-- It suffices for the target to occupy a fraction 2⁻³¹ of all residues. -/
theorem good_start_all {q : ℕ} {G : ℕ → Prop} (S : Finset (ZMod (3 ^ q)))
    (hd : 3 ^ q ≤ 2 ^ 31 * S.card)
    (hS : ∀ v : ℕ, Odd v → (v : ZMod (3 ^ q)) ∈ S → G v) :
    Good q G (q + 1) 0 22000 := by
  have hcard : P (q + 1) ≤ 2 ^ 31 * (fiber (q + 1) (Can q G (q + 1) 0) 2).card :=
    hd.trans (Nat.mul_le_mul_left _ (start_count S hS))
  obtain ⟨hk, hl⟩ := start_loss hcard
  refine ⟨by omega, ⟨2, by norm_num, card_pos.mp hk, ?_⟩, fun hf => by omega⟩
  rw [show ((22000 : ℕ) : ℝ) / 1000 = 22 by norm_num]
  exact hl

/-- Density 2⁻³⁰ relative to the 2 P q units is sufficient. -/
theorem good_start {q : ℕ} {G : ℕ → Prop} (S : Finset (ZMod (3 ^ q)))
    (hd : 2 * P q ≤ 2 ^ 30 * S.card)
    (hS : ∀ v : ℕ, Odd v → (v : ZMod (3 ^ q)) ∈ S → G v) :
    Good q G (q + 1) 0 22000 := by
  have hp : 3 ^ q ≤ 3 * P q := by
    unfold P
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  exact good_start_all S (by omega) hS

end FourRoute
end
