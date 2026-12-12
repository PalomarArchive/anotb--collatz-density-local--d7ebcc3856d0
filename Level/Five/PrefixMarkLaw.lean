module

public import Level.Five.PrefixMarkDefs

/-!
# Absolute convergence for bounded tests of the total

Every marked summand is dominated by its original geometric mass.
This gives the unit bound both before a cut and on every continuation.
-/

@[expose] public section
namespace CollatzLocal.Five.Marked
open CollatzPosDens

theorem geometric_total (d : ℕ) :
    HasSum (fun w : {w : Word | w.length = d} => ((2 : ℝ) ^ (w : Word).valSum)⁻¹) 1 := by
  have hs := ENNReal.summable_toReal (f := fun w : {w : Word | w.length = d} =>
    (w : Word).massWeight) (by rw [← geomMass_def, geomMass_setOf_length_eq]; simp)
  have h := congrArg ENNReal.toReal (geomMass_setOf_length_eq d)
  rw [geomMass_def, ENNReal.tsum_toReal_eq (fun w => by simp [Word.massWeight]),
    ENNReal.toReal_one] at h
  have ht := hs.hasSum
  rw [h] at ht
  simpa [Word.massWeight, ENNReal.toReal_pow, ENNReal.toReal_inv] using ht

theorem Bounded.term_le {f : ℕ → ℂ} (hf : Bounded f) (s : ℕ) (x : ResidueGroup s) (w : Word) :
    ‖term s x f w‖ ≤ ((2 : ℝ) ^ w.valSum)⁻¹ := by
  rw [term, norm_mul, norm_mul, AddChar.norm_apply, mul_one, norm_inv, norm_pow, Complex.norm_ofNat]
  exact mul_le_of_le_one_right (by positivity) (hf _)

theorem Bounded.summable_norm {f : ℕ → ℂ} (hf : Bounded f) (s d : ℕ) (x : ResidueGroup s) :
    Summable fun w : {w : Word | w.length = d} => ‖term s x f w‖ :=
  (geometric_total d).summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun w => hf.term_le s x w)

theorem Bounded.norm_core_le_one {f : ℕ → ℂ} (hf : Bounded f) (s d : ℕ) (x : ResidueGroup s) :
    ‖core s d x f‖ ≤ 1 := by
  have ht := geometric_total d
  have hs := hf.summable_norm s d x
  exact (norm_tsum_le_tsum_norm hs).trans
    ((hs.tsum_le_tsum (fun w : {w : Word | w.length = d} => hf.term_le s x w)
      ht.summable).trans_eq ht.tsum_eq)

theorem Bounded.norm_dft_le_one {f : ℕ → ℂ} (hf : Bounded f) (s : ℕ) (x : ResidueGroup s) :
    ‖dft s x f‖ ≤ 1 := hf.norm_core_le_one s s x

theorem Bounded.norm_continuation_le_one {f : ℕ → ℂ} (hf : Bounded f)
    (s t j : ℕ) (x : ResidueGroup s) : ‖continuation s t j x f‖ ≤ 1 :=
  (hf.shift t).norm_core_le_one _ _ _

theorem Bound.one (s : ℕ) : Bound s 1 := fun x _ _ hf => hf.norm_dft_le_one s x

theorem Bound.weaken {s : ℕ} {B C : ℝ} (h : Bound s B) (hBC : B ≤ C) : Bound s C :=
  fun x hx f hf => (h x hx f hf).trans hBC

theorem Bound.unmarked {s : ℕ} {C : ℝ} (h : Bound s C) {x : ResidueGroup s} (hx : IsUnit x) :
    ‖refLawDft s x‖ ≤ C := by
  rw [← dft_one]
  exact h x hx _ fun _ => by simp

/-- Restricting the total to any set still uses just one bounded test. -/
theorem Bounded.indicator {f : ℕ → ℂ} (hf : Bounded f) (A : Set ℕ) : Bounded (A.indicator f) := by
  intro n
  by_cases hn : n ∈ A
  · rw [Set.indicator_of_mem hn]
    exact hf n
  · rw [Set.indicator_of_notMem hn, norm_zero]
    exact zero_le_one

theorem Bound.interval {s : ℕ} {C : ℝ} (h : Bound s C) {x : ResidueGroup s} (hx : IsUnit x)
    (lo hi : ℕ) :
    ‖dft s x (fun n => if lo ≤ n ∧ n ≤ hi then 1 else 0)‖ ≤ C := by
  apply h x hx
  intro n
  by_cases hn : lo ≤ n ∧ n ≤ hi <;> simp [hn]

end CollatzLocal.Five.Marked
end
