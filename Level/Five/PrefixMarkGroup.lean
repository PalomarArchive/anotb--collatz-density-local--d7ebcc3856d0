module

public import Level.Five.PrefixMarkCut

/-!
# Grouping marked continuations by the number of ones

Before exhaustion the phase sum is the same packet as for the unmarked
transform. At and beyond exhaustion the sum retains each path's own mark.
The same distinction applies when a previous cut has read `i` ones.
-/

@[expose] public section
namespace CollatzLocal.Five.Marked
open Finset CollatzPosDens CollatzPosDens.Level.FixedTime CollatzLocal.Binary

/-- Unnormalized contribution of one count from a cut with `d` letters remaining. -/
noncomputable def fiber (s d t j : ℕ) (x : ResidueGroup s) (f : ℕ → ℂ) : ℂ :=
  ∑ w ∈ part t j, branch s d x f w

theorem core_grouped (s d t : ℕ) (x : ResidueGroup s) {f : ℕ → ℂ} (hf : Bounded f) :
    (2 : ℂ) ^ t * core s d x f = ∑ j ∈ range (t + 1), fiber s d t j x f := by
  rw [core_cut s d t x hf]
  exact (sum_fiberwise_of_maps_to (s := allWords t) (g := ones) (t := range (t + 1))
    (fun _ hw => Kraw.ones_mem hw) (branch s d x f)).symm

theorem fiber_lt {s d j : ℕ} (hj : j < d) (t : ℕ) (x : ResidueGroup s) (f : ℕ → ℂ) :
    fiber s d t j x f = packet s t j x *
      core s (d - j) (3 ^ j * (x * ((2 : ResidueGroup s)⁻¹) ^ t)) (shift t f) := by
  rw [fiber, packet, sum_mul]
  refine sum_congr rfl fun w hw => ?_
  obtain ⟨hw, he⟩ := mem_filter.mp hw
  rw [branch_lt x f (he.trans_lt hj), he, mem_allWords.mp hw]

theorem Bounded.norm_fiber_le {f : ℕ → ℂ} (hf : Bounded f) (s d t j : ℕ) (x : ResidueGroup s) :
    ‖fiber s d t j x f‖ ≤ (t.choose j : ℝ) := by
  rw [fiber]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun w _ => hf.norm_branch_le_one s d x w).trans_eq ?_)
  rw [sum_const, nsmul_eq_mul, mul_one, part, bin_card]

theorem norm_packet_le (s t j : ℕ) (x : ResidueGroup s) : ‖packet s t j x‖ ≤ (t.choose j : ℝ) := by
  rw [packet]
  refine (norm_sum_le _ _).trans_eq ?_
  simp [AddChar.norm_apply, part, bin_card]

/-- Average conditioned on a prescribed count. Empty fibers give zero. -/
noncomputable def conditional (s t j : ℕ) (x : ResidueGroup s) (f : ℕ → ℂ) : ℂ :=
  fiber s s t j x f / (t.choose j : ℂ)

theorem Bounded.norm_conditional_le_one {f : ℕ → ℂ} (hf : Bounded f)
    (s t j : ℕ) (x : ResidueGroup s) : ‖conditional s t j x f‖ ≤ 1 := by
  rw [conditional, norm_div, Complex.norm_natCast]
  rcases Nat.eq_zero_or_pos (t.choose j) with h | h
  · simp [h]
  · rw [div_le_iff₀ (Nat.cast_pos.mpr h), one_mul]
    exact hf.norm_fiber_le _ _ _ _ _

/-- The exact cut by count. The last case never translates the completed mark by `t`. -/
theorem grouped (s t : ℕ) (x : ResidueGroup s) {f : ℕ → ℂ} (hf : Bounded f) :
    (2 : ℂ) ^ t * dft s x f = ∑ j ∈ range (t + 1),
      if j < s then packet s t j x * continuation s t j x f else fiber s s t j x f := by
  rw [dft, core_grouped s s t x hf]
  refine sum_congr rfl fun j _ => ?_
  split
  · next hj => exact fiber_lt hj t x f
  · rfl

theorem grouped_before {s t : ℕ} (ht : t < s) (x : ResidueGroup s) {f : ℕ → ℂ} (hf : Bounded f) :
    (2 : ℂ) ^ t * dft s x f =
      ∑ j ∈ range (t + 1), packet s t j x * continuation s t j x f := by
  rw [grouped s t x hf]
  exact sum_congr rfl fun j hj => ite_eq_left ((mem_range_succ_iff.mp hj).trans_lt ht)

/-- The second cut recombines the mark shifts and the powers of three. -/
theorem fiber_next {s i j : ℕ} (hij : i + j < s) (k m : ℕ) (x : ResidueGroup s) (f : ℕ → ℂ) :
    fiber s (s - i) m j (3 ^ i * (x * ((2 : ResidueGroup s)⁻¹) ^ k)) (shift k f) =
      packet s m j (3 ^ i * (x * ((2 : ResidueGroup s)⁻¹) ^ k)) *
        continuation s (k + m) (i + j) x f := by
  rw [fiber_lt (by omega : j < s - i), Nat.sub_sub, shift_shift, continuation]
  rw [show 3 ^ j * (3 ^ i * (x * 2⁻¹ ^ k) * 2⁻¹ ^ m) =
    3 ^ (i + j) * (x * 2⁻¹ ^ (k + m)) by rw [pow_add, pow_add]; ring]

theorem grouped_after (s k i m : ℕ) (x : ResidueGroup s) {f : ℕ → ℂ} (hf : Bounded f) :
    (2 : ℂ) ^ m * continuation s k i x f =
      ∑ j ∈ range (m + 1), if i + j < s then
        packet s m j (3 ^ i * (x * ((2 : ResidueGroup s)⁻¹) ^ k)) *
          continuation s (k + m) (i + j) x f
      else fiber s (s - i) m j (3 ^ i * (x * ((2 : ResidueGroup s)⁻¹) ^ k)) (shift k f) := by
  rw [continuation, core_grouped _ _ _ _ (hf.shift k)]
  refine sum_congr rfl fun j _ => ?_
  split
  · next hij => exact fiber_next hij k m x f
  · rfl

end CollatzLocal.Five.Marked
end
