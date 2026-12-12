module

public import Level.Five.HarperCube
public import Level.Five.HarperPower

/-!
# Three marks on 166 bits

The discrete Harper inequality uses only oddness of the multiplier and
of the ordered coefficients. The four-letter rule uses the multiplier
−243 and repeats 27, 9, 3 in increasing order of bit position.
-/

@[expose] public section
namespace FourRoute
open Finset

/-- The 166-bit expansion inequality permits an arbitrary integral offset. -/
theorem Harper.covers_power {b e : ℤ} {c : ℕ → ℤ} (hb : Odd b) (hc : ∀ i, Odd (c i))
    {X Y : Finset ℕ} (hX : X ⊆ range (2 ^ 166)) (hY : Y ⊆ range (2 ^ 166))
    (h : Harper.Covers 166 3 b e c X Y) :
    ((X.card : ℝ) / 2 ^ 166) ^ (113 / 125 : ℝ) ≤ (Y.card : ℝ) / 2 ^ 166 := by
  have hx : X.card ≤ 2 ^ 166 := (card_le_card hX).trans_eq (card_range _)
  exact (Harper.curve_power hx).trans
    (div_le_div_of_nonneg_right (Harper.covers_curve hb hc hX hY h) (by positivity))

/-- Expansion with the three ordered marks of the four-letter block. -/
theorem harper166 : Harper166 := by
  intro X Y hX hY h
  have hc : ∀ i, Odd (coeff i) := fun _ => Odd.pow (by decide : Odd (3 : ℤ))
  apply Harper.covers_power (e := 0) (by decide : Odd (-243 : ℤ)) hc hX hY
  intro x hx y hy j hj w hw he
  rw [add_zero] at he
  exact h x hx y hy ⟨j, hj, w, hw, he⟩

end FourRoute
end
