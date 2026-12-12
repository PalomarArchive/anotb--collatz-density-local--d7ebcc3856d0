module

public import Level.Five.PrefixMarkLaw

/-!
# Attainment of the marked maximum

Group the absolutely convergent geometric sum by the exact total. A
single mark can align all of these complex slices, so the supremum is
attained. The remaining maximization is over the finite unit group.
-/

@[expose] public section
namespace CollatzLocal.Five.Marked
open Finset CollatzPosDens

/-- Joint Fourier coefficient at a single exact total. -/
noncomputable def slice (s : ℕ) (x : ResidueGroup s) (n : ℕ) : ℂ :=
  dft s x (fun m => if m = n then 1 else 0)

theorem slice_series (s : ℕ) (x : ResidueGroup s) {f : ℕ → ℂ} (hf : Bounded f) :
    HasSum (fun n => slice s x n * f n) (dft s x f) := by
  let total : {w : Word | w.length = s} → ℕ := fun w => (w : Word).valSum
  have h := (hf.summable_norm s s x).of_norm.hasSum.tsum_fiberwise total
  suffices he : (fun n => ∑' w : ↥(total ⁻¹' {n}), term s x f (w.val : Word)) =
      fun n => slice s x n * f n by
    rw [he] at h
    exact h
  funext n
  rw [tsum_subtype (total ⁻¹' {n}) (fun w => term s x f (w : Word)), slice, dft, core,
    ← tsum_mul_right]
  refine tsum_congr fun w => ?_
  by_cases he : (w : Word).valSum = n
  · rw [Set.indicator_of_mem (show w ∈ total ⁻¹' {n} from he)]
    simp [term, he]
  · rw [Set.indicator_of_notMem (show w ∉ total ⁻¹' {n} from he)]
    simp [term, he]

theorem summable_norm_slice (s : ℕ) (x : ResidueGroup s) :
    Summable fun n => ‖slice s x n‖ := by
  have h : Bounded (fun _ => 1) := fun _ => by simp
  simpa using (slice_series s x h).summable.norm

/-- On a zero slice, the choice of mark is immaterial and the quotient is zero. -/
noncomputable def optimal (s : ℕ) (x : ResidueGroup s) (n : ℕ) : ℂ :=
  (‖slice s x n‖ : ℂ) / slice s x n

theorem optimal_bounded (s : ℕ) (x : ResidueGroup s) : Bounded (optimal s x) := by
  intro n
  rw [optimal, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
  by_cases h : slice s x n = 0
  · simp [h]
  · rw [div_self (norm_ne_zero_iff.mpr h)]

theorem norm_optimal (s : ℕ) (x : ResidueGroup s) :
    ‖dft s x (optimal s x)‖ = ∑' n, ‖slice s x n‖ := by
  have ha (n : ℕ) : slice s x n * optimal s x n = (‖slice s x n‖ : ℂ) := by
    unfold optimal
    by_cases h : slice s x n = 0
    · simp [h]
    · exact mul_div_cancel₀ _ h
  rw [← (slice_series s x (optimal_bounded s x)).tsum_eq, tsum_congr ha,
    ← Complex.ofReal_tsum, Complex.norm_real,
    Real.norm_of_nonneg (tsum_nonneg fun _ => norm_nonneg _)]

theorem norm_dft_le_optimal (s : ℕ) (x : ResidueGroup s) {f : ℕ → ℂ} (hf : Bounded f) :
    ‖dft s x f‖ ≤ ‖dft s x (optimal s x)‖ := by
  have h := slice_series s x hf
  rw [norm_optimal, ← h.tsum_eq]
  refine (norm_tsum_le_tsum_norm h.summable.norm).trans
    (h.summable.norm.tsum_le_tsum ?_ (summable_norm_slice s x))
  intro n
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (hf n)

theorem bound_iff_slices (s : ℕ) (C : ℝ) :
    Bound s C ↔ ∀ x : ResidueGroup s, IsUnit x → (∑' n, ‖slice s x n‖) ≤ C := by
  constructor
  · intro h x hx
    rw [← norm_optimal]
    exact h x hx _ (optimal_bounded s x)
  · intro h x hx f hf
    refine (norm_dft_le_optimal s x hf).trans ?_
    rw [norm_optimal]
    exact h x hx

theorem exists_peak (s : ℕ) :
    ∃ x : ResidueGroup s, IsUnit x ∧ ∃ f : ℕ → ℂ, Bounded f ∧ Bound s ‖dft s x f‖ := by
  classical
  let U := (univ : Finset (ResidueGroup s)).filter IsUnit
  obtain ⟨x, hx, hm⟩ := exists_max_image U (fun y => ‖dft s y (optimal s y)‖)
    ⟨1, mem_filter.mpr ⟨mem_univ _, isUnit_one⟩⟩
  refine ⟨x, (mem_filter.mp hx).2, optimal s x, optimal_bounded s x, ?_⟩
  intro y hy _ hf
  exact (norm_dft_le_optimal s y hf).trans (hm y (mem_filter.mpr ⟨mem_univ _, hy⟩))

end CollatzLocal.Five.Marked
end
