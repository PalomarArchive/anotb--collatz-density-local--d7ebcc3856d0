module

public import Level.Five.EntryPriceDefs
public import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Exact count windows

The two adjacent square tests certify the natural and real ceilings
without computing a square root during the finite replay.
-/

@[expose] public section

namespace CollatzLocal.Five.Entry

theorem Root.nat {a b w : ℕ} (h : Root a b w) (hb : 0 < b) :
    w = Nat.sqrt ((a - 1) / b) + 1 := by
  obtain ⟨hw, hlo, hhi⟩ := h
  have he : w - 1 = Nat.sqrt ((a - 1) / b) := by
    apply Nat.eq_sqrt'.mpr
    constructor
    · rw [Nat.le_div_iff_mul_le hb, Nat.mul_comm]
      omega
    · rw [Nat.sub_add_cancel hw, Nat.div_lt_iff_lt_mul hb, Nat.mul_comm]
      omega
  omega

theorem Root.ceil {a b w : ℕ} (h : Root a b w) (hb : 0 < b) :
    ⌈√((a : ℝ) / b)⌉₊ = w := by
  obtain ⟨hw, hlo, hhi⟩ := h
  have hbr : (0 : ℝ) < b := by exact_mod_cast hb
  rw [Nat.ceil_eq_iff hw.ne', Real.lt_sqrt (by positivity), Real.sqrt_le_iff]
  refine ⟨?_, by positivity, ?_⟩
  · rw [lt_div_iff₀ hbr, mul_comm]
    exact_mod_cast hlo
  · rw [div_le_iff₀ hbr, mul_comm]
    exact_mod_cast hhi

theorem Stage.Valid.at_of_prefix {x : Stage} (h : x.Valid)
    (hS : x.S = Entry.S x.j) (hR : x.R = Entry.R x.j) : x.At := by
  have hw : x.Windows := h.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨hb, hb', hr, hr', _⟩ := hw
  have hr0 : x.r = radiusOf x.j x.S := hr.nat (by unfold radDen; split <;> decide)
  have hr1 : x.r' = radiusOf (x.j + 1) (x.S + x.B) :=
    hr'.nat (by unfold radDen; split <;> decide)
  have hs : x.S + x.B = Entry.S (x.j + 1) := by rw [hb, hS, S_next, Entry.B]
  refine ⟨hS, hR, ?_, ?_, ?_, ?_⟩
  · rw [hb, hS, Entry.B]
  · rw [hr0, hS, Entry.r]
  · rw [hb', hs, Entry.B]
  · rw [hr1, hs, Entry.r]

theorem Band.Valid.residual {b : Band} {x : Stage} (h : b.Valid x)
    {a d : ℕ} (ha : b.m < a) (han : a ≤ b.n) (hd : b.dmin ≤ d) (hd' : d ≤ b.dmax) :
    1158 ≤ a - d ∧ a - d ≤ 52160488 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hlo, hhi⟩ := h
  omega

theorem Band.Valid.interval {b : Band} {x : Stage} (h : b.Valid x) :
    0 < b.s ∧ b.s < b.t := by
  obtain ⟨_, _, _, _, _, _, _, hmin, _, hlo, _⟩ := h
  unfold Band.s Band.t
  omega

theorem start :
    S 0 = 177241 ∧ R 0 = 1263 ∧ B 0 = 18611 ∧ r 0 = 464 ∧
    S 0 / 2 - R 0 ≥ 8 ∧ S 0 / 2 + R 0 + (B 0 / 2 + r 0) = 99652 ∧
    bound (R 1) = 2595 ∧ 100 * 6561 * bound (R 1) < 9 * 2 ^ 30 := by
  have hr : r 0 = 464 := (Root.nat (a := radNum 0 (S 0)) (b := radDen (S 0))
    (w := 464) (by decide +kernel) (by decide +kernel)).symm
  rw [R_next, hr]
  decide +kernel

end CollatzLocal.Five.Entry
end
