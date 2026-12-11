module

public import Level.Route.Defs

/-!
# Combining the signed rows with the high-bit correction

Subtract the correction by interchanging its two representatives. Both sides
then have exactly the same total number of summands.
-/

@[expose] public section

namespace Route

open Finset
open scoped Pointwise

private theorem combine_aux {G : Type} [AddCommGroup G] [DecidableEq G]
    {T : Finset G} {k l : ℕ} {v c y : G}
    (hv : v ∈ k • T - k • T) (hc : c ∈ l • T - l • T) (hcast : v - y = c) :
    y ∈ (k + l) • T - (k + l) • T := by
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.mem_sub.mp hv
  obtain ⟨d, hd, e, he', hde⟩ := Finset.mem_sub.mp hc
  rw [add_nsmul]
  refine Finset.mem_sub.mpr
    ⟨a + e, Finset.add_mem_add ha he', b + d, Finset.add_mem_add hb hd, ?_⟩
  calc
    a + e - (b + d) = (a - b) - (d - e) := by abel
    _ = _ := by rw [hab, hde, ← hcast, sub_sub_cancel]

/-- Reduce the integer identity modulo the ternary period and join both counts. -/
theorem combine_mod {n : ℕ} {T : Finset (ZMod (P n))} {x c : ℤ} {v : ℕ → ℤ}
    (k l : ℕ) (hl : l = rows n + k)
    (hv : (∑ i ∈ range (rows n), (v i : ZMod (P n))) ∈ rows n • T - rows n • T)
    (hc : ((2 : ZMod (P n)) ^ (bits n + 1) * (c : ZMod (P n))) ∈ k • T - k • T)
    (he : (∑ i ∈ range (rows n), v i) - 2 * x = 2 ^ (bits n + 1) * c) :
    (2 : ZMod (P n)) * (x : ZMod (P n)) ∈ l • T - l • T := by
  rw [hl]
  have hcast := congrArg (fun z : ℤ => (z : ZMod (P n))) he
  simp only [Int.cast_sub, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_ofNat] at hcast
  exact combine_aux (k := rows n) (l := k) (T := T) hv hc hcast

/-- Choose the least nonnegative representative after division by two. -/
theorem halve {n : ℕ} (a : ZMod (P n)) :
    ∃ x : ℤ, 0 ≤ x ∧ x < (P n : ℤ) ∧ (2 : ZMod (P n)) * (x : ZMod (P n)) = a := by
  have hcop : Nat.Coprime 2 (P n) := Nat.Coprime.pow_right _ (by decide)
  have htwo : (2 : ZMod (P n)) * (2 : ZMod (P n))⁻¹ = 1 := by
    simpa using ZMod.coe_mul_inv_eq_one 2 hcop
  let b := (2 : ZMod (P n))⁻¹ * a
  refine ⟨(b.val : ℤ), Int.natCast_nonneg _, Int.ofNat_lt.mpr (ZMod.val_lt b), ?_⟩
  rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  unfold b
  rw [← mul_assoc, htwo, one_mul]

end Route
