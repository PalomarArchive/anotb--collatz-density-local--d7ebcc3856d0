module

public import Level.Five.PrefixMarkStep
public import Level.Five.KrawPhaseWord
public import Level.Dyadic.Group

/-!
# A binary cut stopped at the last letter

A completed path ignores all padding bits, including their effect on
the mark. When letters remain, the entire shift is the cut length and
the only dependence of the continuation on the bits is their count.
-/

@[expose] public section
namespace CollatzLocal.Five.Marked
open Finset CollatzPosDens CollatzPosDens.Level.FixedTime CollatzLocal.Binary

/-- Position of the `d`-th one, or the length if fewer than `d` ones occur. -/
def stop : ℕ → BWord → ℕ
  | 0, _ => 0
  | _ + 1, [] => 0
  | d + 1, false :: w => 1 + stop (d + 1) w
  | d + 1, true :: w => 1 + stop d w

/-- Expectation conditional on the prescribed bits. A zero remaining depth
freezes the mark immediately, even if more bits were prescribed. -/
noncomputable def branch (s d : ℕ) (x : ResidueGroup s) (f : ℕ → ℂ) (w : BWord) : ℂ :=
  match d, w with
  | 0, _ => f 0
  | d + 1, [] => core s (d + 1) x f
  | d + 1, false :: w => branch s (d + 1) (x * 2⁻¹) (shift 1 f) w
  | d + 1, true :: w => fxChar s (-(x * 2⁻¹)) *
      branch s d (3 * (x * 2⁻¹)) (shift 1 f) w
termination_by structural w

@[simp] theorem branch_nil (s d : ℕ) (x : ResidueGroup s) (f : ℕ → ℂ) :
    branch s d x f [] = core s d x f := by
  cases d <;> simp [branch]

theorem branch_exhausted {s d : ℕ} (x : ResidueGroup s) (f : ℕ → ℂ) {w : BWord}
    (hw : d ≤ ones w) : ‖branch s d x f w‖ = ‖f (stop d w)‖ := by
  induction w generalizing d x f with
  | nil =>
    have hd : d = 0 := by simpa using hw
    simp [hd, stop]
  | cons b w ih =>
    cases d with
    | zero => simp [branch, stop]
    | succ d =>
      cases b with
      | false =>
        have h : d + 1 ≤ ones w := by simpa [ones] using hw
        rw [branch, stop, ih _ _ h, shift]
      | true =>
        have h : d ≤ ones w := by simpa [ones] using hw
        rw [branch, stop, norm_mul, AddChar.norm_apply, one_mul, ih _ _ h, shift]

/-- If the cut precedes exhaustion, the mark is translated by the full length. -/
theorem branch_lt {s d : ℕ} (x : ResidueGroup s) (f : ℕ → ℂ) {w : BWord} (hw : ones w < d) :
    branch s d x f w =
      fxChar s (-(x * (num w : ResidueGroup s) * ((2 : ResidueGroup s)⁻¹) ^ w.length)) *
        core s (d - ones w) (3 ^ ones w * (x * ((2 : ResidueGroup s)⁻¹) ^ w.length))
          (shift w.length f) := by
  induction w generalizing d x f with
  | nil => simp [num]
  | cons b w ih =>
    cases d with
    | zero => omega
    | succ d =>
      cases b with
      | false =>
        have h : ones w < d + 1 := by simpa [ones] using hw
        have ho : ones (false :: w) = ones w := by simp [ones]
        rw [branch, ih _ _ h, num, ho, List.length_cons, shift_shift, Nat.add_comm 1 w.length,
          mul_right_comm x (2⁻¹) (num w : ResidueGroup s), mul_assoc (x * (num w : ResidueGroup s)),
          mul_assoc x (2⁻¹), ← pow_succ']
      | true =>
        have h : ones w < d := by simpa [ones] using hw
        have ho : ones (true :: w) = ones w + 1 := by simp [ones]
        have hp : -(x * 2⁻¹) + -(3 * (x * 2⁻¹) * (num w : ResidueGroup s) * 2⁻¹ ^ w.length) =
            -(x * (2 ^ w.length + 3 * (num w : ResidueGroup s)) * 2⁻¹ ^ (w.length + 1)) := by
          rw [pow_succ]
          linear_combination (x * 2⁻¹) * (two_pow_mul_inv_two_pow s w.length)
        have he : 3 ^ ones w * (3 * (x * 2⁻¹) * 2⁻¹ ^ w.length) =
            3 ^ (ones w + 1) * (x * 2⁻¹ ^ (w.length + 1)) := by ring
        rw [branch, ih _ _ h, ← mul_assoc, ← AddChar.map_add_eq_mul, hp, he, num, ho,
          List.length_cons, shift_shift, Nat.add_comm 1 w.length, Nat.add_sub_add_right,
          Nat.cast_add, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat]

theorem Bounded.norm_branch_le_one {f : ℕ → ℂ} (hf : Bounded f)
    (s d : ℕ) (x : ResidueGroup s) (w : BWord) : ‖branch s d x f w‖ ≤ 1 := by
  rcases lt_or_ge (ones w) d with hw | hw
  · rw [branch_lt x f hw, norm_mul, AddChar.norm_apply, one_mul]
    exact (hf.shift _).norm_core_le_one _ _ _
  · rw [branch_exhausted x f hw]
    exact hf _

/-- Exact cut identity in the original residue ring, valid at every binary length. -/
theorem core_cut (s d t : ℕ) (x : ResidueGroup s) {f : ℕ → ℂ} (hf : Bounded f) :
    (2 : ℂ) ^ t * core s d x f = ∑ w ∈ allWords t, branch s d x f w := by
  induction t generalizing d x f with
  | zero => simp [allWords]
  | succ t ih =>
    cases d with
    | zero => simp [branch, card_allWords, nsmul_eq_mul]
    | succ d =>
      rw [pow_succ (2 : ℂ), mul_assoc, cut_step s d x hf, mul_add,
        mul_left_comm ((2 : ℂ) ^ t) (fxChar s _), ih _ _ (hf.shift 1), ih _ _ (hf.shift 1),
        mul_sum, Kraw.sum_words_cons]
      simp only [branch]

theorem cut (s t : ℕ) (x : ResidueGroup s) {f : ℕ → ℂ} (hf : Bounded f) :
    (2 : ℂ) ^ t * dft s x f = ∑ w ∈ allWords t, branch s s x f w := core_cut s s t x hf

end CollatzLocal.Five.Marked
end
