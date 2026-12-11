module

public import Level.Route.Packed
public import Level.Route.Pad
public import Level.Route.Balanced
public import Level.Route.Magnitude
public import Level.Route.Lead
public import Level.Route.Encode
public import Level.Route.Carry
public import Level.Route.Combine
public import Level.Route.Correction

/-! # A full difference cover at each precision -/

@[expose] public section

namespace Route

open Finset
open scoped Pointwise

/-- A balanced sum of differences hits all residues. The arithmetic
only requires oddness of the ternary modulus in the carry calculation. -/
theorem covers {n : ℕ} (hs : Size n) : Covers n := by
  classical
  intro z y hz
  generalize hl : cost n = l
  apply Finset.eq_univ_of_forall
  intro t
  obtain ⟨x, hx, hx', rfl⟩ := halve (n := n) t
  have hu : 100 ≤ w n := by
    have h0 := hs.1
    unfold w
    omega
  obtain ⟨a,b,hab,h⟩ := encode hs
    (fun v => digit_of_lists hu (signed_bits_balanced _ hu v)) (Q * x)
  have hrows : ∀ i, i < rows n → ∃ v : ℤ,
      (v : ZMod (P n)) ∈ shifts n z y - shifts n z y ∧
      |Q * v| ≤ (2 : ℤ) ^ (bits n + period + 128) ∧
      (2 : ℤ) ^ (bits n + 1) ∣ Q * v - (tail (a i) - tail (b i)) := by
    intro i hi
    have ha : Slots n (a i) :=
      fun j hj => ⟨(hab i hi j hj).1, (hab i hi j hj).2.1⟩
    have hb : Slots n (b i) := fun j hj => (hab i hi j hj).2.2
    exact packed hs hz y (lead_word hz y) (block_mag (n := n)) ha hb
  choose! v hv using hrows
  obtain ⟨c,hc⟩ := quotient h v (fun i hi => (hv i hi).2.2)
  have hmag := magnitude hs hx hx' v (fun i hi => (hv i hi).2.1) hc
  have hm := sum_pairs (shifts n z y) (k := rows n)
    (fun i => (v i : ZMod (P n))) (fun i hi => (hv i hi).1)
  have hpow := correct hs hz y leading
  unfold cost at hl
  generalize extra = k at hpow hmag hl
  exact combine_mod (v := v) k l hl.symm hm (carry_mod (n := n) k hpow hmag) hc

end Route
