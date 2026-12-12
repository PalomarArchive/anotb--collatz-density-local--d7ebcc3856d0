module

public import Level.Five.PrefixMarkSlice
public import Level.Five.MarkedStreamDefs

/-!
# Character on the padded binary word

After the last required one, the residual frequency vanishes. The whole
binary word therefore gives the same phase as the stopped prefix, while
the mark still sees just the position of that one.
-/

@[expose] public section
namespace CollatzLocal.Five.Marked
open Finset CollatzPosDens CollatzPosDens.Level.FixedTime

theorem headResidue_false (s : ℕ) (w : BWord) :
    headResidue s (false :: w) = 2⁻¹ * headResidue s w := by
  have h : headResidue s [false] = 0 := by
    rw [headResidue, dyadicRed_boff (m := 0) _ _ (by norm_num [boff])]
    simp
  simpa [h, ones] using headResidue_append s [false] w

theorem headResidue_true (s : ℕ) (w : BWord) :
    headResidue s (true :: w) = 2⁻¹ + 3 * 2⁻¹ * headResidue s w := by
  have h : headResidue s [true] = 2⁻¹ := by
    rw [headResidue, dyadicRed_boff (m := 1) _ _ (by norm_num [boff])]
    simp
  simpa [h, ones] using headResidue_append s [true] w

/-- The exact phase, including the bits after the stopping time. -/
theorem branch_finished {s d : ℕ} (x : ResidueGroup s) (f : ℕ → ℂ)
    (hx : 3 ^ d * x = 0) {w : BWord} (hw : d ≤ ones w) :
    branch s d x f w = fxChar s (-(headResidue s w * x)) * f (stop d w) := by
  induction w generalizing d x f with
  | nil =>
    have hd : d = 0 := by simpa using hw
    subst d
    have he : x = 0 := by simpa using hx
    simp [he, stop]
  | cons b w ih =>
    cases d with
    | zero =>
      have he : x = 0 := by simpa using hx
      simp [he, branch, stop]
    | succ d =>
      cases b with
      | false =>
        have ho : d + 1 ≤ ones w := by simpa [ones] using hw
        have hk : 3 ^ (d + 1) * (x * 2⁻¹) = 0 := by rw [← mul_assoc, hx, zero_mul]
        rw [branch, ih _ _ hk ho, stop, shift, headResidue_false]
        congr 2
        ring
      | true =>
        have ho : d ≤ ones w := by simpa [ones] using hw
        have hk : 3 ^ d * (3 * (x * 2⁻¹)) = 0 := by
          rw [← mul_assoc, ← pow_succ, ← mul_assoc, hx, zero_mul]
        rw [branch, ih _ _ hk ho, stop, shift, ← mul_assoc, ← AddChar.map_add_eq_mul,
          headResidue_true]
        congr 2
        ring

/-- Retain a mark only on totals that have already stopped by the horizon. -/
def through (L : ℕ) (f : ℕ → ℂ) (n : ℕ) : ℂ := if n ≤ L then f n else 0

theorem Bounded.through {f : ℕ → ℂ} (hf : Bounded f) (L : ℕ) : Bounded (through L f) := by
  intro n
  by_cases hn : n ≤ L
  · simpa [Marked.through, hn] using hf n
  · simp [Marked.through, hn]

/-- Finite expression for a cutoff of the marked law in any ambient ring. -/
theorem core_through {s d : ℕ} (L : ℕ) (x : ResidueGroup s) (hx : 3 ^ d * x = 0)
    {f : ℕ → ℂ} (hf : Bounded f) :
    ((2 : ℂ) ^ L)⁻¹ * (∑ w ∈ allWords L with d ≤ ones w,
      fxChar s (-(headResidue s w * x)) * f (stop d w)) = core s d x (through L f) := by
  calc
    _ = ((2 : ℂ) ^ L)⁻¹ * ∑ w ∈ allWords L, branch s d x (through L f) w := by
      rw [sum_filter]
      refine congrArg (((2 : ℂ) ^ L)⁻¹ * ·) (sum_congr rfl fun w hw => ?_)
      have hl := mem_allWords.mp hw
      by_cases h : d ≤ ones w
      · rw [ite_eq_left h, branch_finished _ _ hx h, through,
          ite_eq_left ((stop_le_length d w).trans_eq hl)]
      · have hz : ∀ n, d - ones w ≤ n → shift w.length (through L f) n = 0 := by
          intro n hn
          rw [shift, through, ite_eq_right (by omega)]
        rw [ite_eq_right h, branch_lt _ _ (lt_of_not_ge h), core_vanish _ _ _ hz, mul_zero]
    _ = _ := by
      rw [← core_cut s d L x (hf.through L),
        inv_mul_cancel_left₀ (pow_ne_zero L (by norm_num : (2 : ℂ) ≠ 0))]

end CollatzLocal.Five.Marked
end
