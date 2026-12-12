module

public import Level.Five.HeadCutFuture
public import Level.Five.HeadBoundSum

/-!
# A band bound for a finite sum of terminal laws

At a given stopping time, the sum of the future probabilities may be
bounded by a constant C. Apply the Fourier bound once to this sum,
then use the head energy inequality on the whole band.
-/

@[expose] public section
namespace CollatzLocal.Five
open Finset CollatzPosDens CollatzPosDens.Level.FixedTime

variable {ι : Type*} {C : ℝ}

namespace Marked

private theorem scaled_bound_sq {s : ℕ} (hs : 1158 ≤ s) {x : ResidueGroup s} (hx : IsUnit x)
    (hC : 0 < C) {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ C) :
    ‖dft s x f‖ ^ 2 ≤ C ^ 2 * ((0.00001 : ℝ) ^ 2 * (1000 / (s : ℝ)) ^ (5 : ℕ)) := by
  let g (n : ℕ) := f n / (C : ℂ)
  have hg : Bounded g := by
    intro n
    unfold g
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hC.le,
      div_le_iff₀ hC, one_mul]
    exact hf n
  have he : dft s x f = (C : ℂ) * dft s x g := by
    rw [dft, dft, core, core, ← tsum_mul_left]
    refine tsum_congr fun w => ?_
    rw [term, term, mul_left_comm (C : ℂ)]
    unfold g
    rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hC.ne')]
  rw [he, norm_mul, Complex.norm_real, Real.norm_of_nonneg hC.le, mul_pow]
  exact mul_le_mul_of_nonneg_left (power_bound_sq hs hx hg) (sq_nonneg _)

theorem shiftedFamily_sum_sq {a d : ℕ} (hs : 1158 ≤ a - d) (H : ℕ)
    {ξ : ResidueGroup a} (hξ : IsUnit ξ) (I : Finset ι)
    (L : ι → ℕ) (R : ι → Finset BWord) (W : ι → ℕ → Finset BWord)
    (hR : ∀ i ∈ I, R i ⊆ allWords (L i))
    (hW : ∀ i ∈ I, ∀ n ≤ L i, W i n ⊆ allWords (L i - n))
    (hmem : ∀ i ∈ I, ∀ v ∈ allWords (L i), a - d ≤ ones v →
      (v ∈ R i ↔ v.drop (stop (a - d) v) ∈ W i (stop (a - d) v)))
    (hC : 0 < C) (hcap : ∀ n, (∑ i ∈ I, if n ≤ L i then bmass (W i n) else 0) ≤ C) :
    ‖∑ i ∈ I, shiftedFamily a d H (L i) (R i) ξ‖ ^ 2 ≤
      C ^ 2 * ((0.00001 : ℝ) ^ 2 * (1000 / ((a - d : ℕ) : ℝ)) ^ (5 : ℕ)) := by
  rw [shiftedFamily_sum_eq (by omega) H ξ I L R W hR hW hmem]
  refine scaled_bound_sq hs (unit_shift (hξ.map _) H) hC fun n => ?_
  have h : 0 ≤ ∑ i ∈ I, if n ≤ L i then bmass (W i n) else 0 := by
    refine sum_nonneg fun i _ => ?_
    split
    · exact sum_nonneg fun _ _ => by positivity
    · exact le_rfl
  rw [Complex.norm_real, Real.norm_of_nonneg h]
  exact hcap n

end Marked

/-- No factor proportional to the number of visits is needed. -/
theorem groupMass_head_families_energy {m n H D : ℕ} {V : Finset BWord} {J : Finset ℕ}
    (hmn : m ≤ n) (hn : n ≤ D) (hV : V ⊆ allWords H) (hJ : ∀ w ∈ V, ones w ∈ J)
    (hdepth : ∀ d ∈ J, d + 1158 ≤ m + 1)
    (I : Finset ι) (L : ι → ℕ) (U : ι → Finset BWord) (R : ι → ℕ → Finset BWord)
    (hU : ∀ i ∈ I, U i ⊆ extend V (L i))
    (hR : ∀ i ∈ I, ∀ d ∈ J, R i d ⊆ allWords (L i))
    (hmem : ∀ i ∈ I, ∀ w ∈ V, ∀ v ∈ allWords (L i), w ++ v ∈ U i ↔ v ∈ R i (ones w))
    (hD : ∀ i ∈ I, H + L i ≤ D) (hC : 0 < C)
    (hfuture : ∀ a, m < a → a ≤ n → ∀ d ∈ J, ∃ W : ι → ℕ → Finset BWord,
      (∀ i ∈ I, ∀ t ≤ L i, W i t ⊆ allWords (L i - t)) ∧
      (∀ i ∈ I, ∀ v ∈ allWords (L i), a - d ≤ ones v →
        (v ∈ R i d ↔ v.drop (Marked.stop (a - d) v) ∈ W i (Marked.stop (a - d) v))) ∧
      (∀ t, (∑ i ∈ I, if t ≤ L i then bmass (W i t) else 0) ≤ C)) :
    residueAvg D (fun y => detail m n (fun z => ∑ i ∈ I, groupMass D (U i) z) y ^ 2) ≤
      (C ^ 2 * ((0.00001 : ℝ) ^ 2 * ∑ d ∈ J, (1000 / ((m + 1 - d : ℕ) : ℝ)) ^ 5)) *
        ∑ d ∈ J, residueAvg n (fun y => headDensity n H V d y ^ 2) := by
  refine head_sum_energy hmn hn _ H V J
    (mul_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => by positivity))) ?_
  intro a hma han ξ hξ
  refine ⟨fun d => ∑ i ∈ I, Marked.shiftedFamily a d H (L i) (R i d) ξ,
    groupMass_head_families_sum_fxDft hV hJ I L U R hU
      (fun i hi _ hw => hR i hi _ (hJ _ hw)) hmem hD (han.trans hn) hξ, ?_⟩
  rw [mul_sum, mul_sum]
  refine sum_le_sum fun d hd => ?_
  obtain ⟨W, hw, hf, hcap⟩ := hfuture a hma han d hd
  have := hdepth d hd
  refine (Marked.shiftedFamily_sum_sq (d := d) (by omega) H hξ I L (fun i => R i d) W
    (fun i hi => hR i hi d hd) hw hf hC hcap).trans ?_
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) (sq_nonneg _)
  exact pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_left (by norm_num) (Nat.cast_pos.mpr (by omega))
      (Nat.cast_le.mpr (by omega))) _

end CollatzLocal.Five
end
