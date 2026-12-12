module

public import Level.Five.IntervalBasic
public import Level.Five.SmoothPush

/-!
# A common interval for bounded carries

For a shift i with i + S ≤ R, the first S terms shifted by i form a
subinterval of the R terms, even if their images in the group repeat.
This gives pointwise domination of the shorter noise law. Homogeneity
and superadditivity of conditional entropy then bound the loss.
-/

@[expose] public section
namespace FourRoute.Smooth
open Finset Real

variable {α Ω : Type*} [Fintype α] [Fintype Ω]

/-- A fraction t of a law p contributes at least t times its entropy. -/
theorem ent_domination [Nonempty α] {p q : α → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hps : ∑ x, p x = 1) (hqs : ∑ x, q x = 1)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (hd : ∀ x, t * p x ≤ q x) :
    ent p ≤ ent q + (1 - t) * log (Fintype.card α) := by
  let r := fun x => q x - t * p x
  have hr : ∀ x, 0 ≤ r x := fun x => sub_nonneg.mpr (hd x)
  have hrow (b : Bool) (x : α) : 0 ≤ (if b then (fun i => t * p i) else r) x := by
    cases b
    · exact hr x
    · exact mul_nonneg ht (hp x)
  have hm := sum_massEnt_le (p := fun b : Bool => if b then (fun i => t * p i) else r) hrow
  simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte] at hm
  have hre : (fun x => t * p x + r x) = q := by
    funext x
    unfold r
    ring
  have hep : massEnt p = ent p := by rw [massEnt, hps, negMulLog_one, sub_zero]
  have heq : massEnt q = ent q := by rw [massEnt, hqs, negMulLog_one, sub_zero]
  rw [massEnt_scale, hre, hep, heq] at hm
  have hb := mul_le_mul_of_nonneg_left (ent_le_log_card p hp hps) (sub_nonneg.mpr ht')
  linarith only [hm, massEnt_nonneg hr, hb]

variable [AddCommGroup α] {S R : ℕ}

omit [Fintype α] in
/-- Multiplicities in the image are counted before reducing to the group. -/
theorem interval_clip (B : α) (hS : 0 < S) {i : ℕ} (hi : i + S ≤ R) (y : α) :
    (S : ℝ) / R * interval B S (y - i • B) ≤ interval B R y := by
  classical
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  have hR' : (0 : ℝ) < R := by exact_mod_cast (show 0 < R by omega)
  let f := fun j : ℕ => if j • B = y then (1 : ℝ) else 0
  have hf (j : ℕ) : 0 ≤ f j := by unfold f; split <;> norm_num
  have hsum : (∑ j ∈ range S, if j • B = y - i • B then (1 : ℝ) else 0) =
      ∑ j ∈ range S, f (i + j) := by
    refine sum_congr rfl fun j _ => ?_
    simp only [f, eq_sub_iff_add_eq, add_nsmul, add_comm (j • B) (i • B)]
  rw [interval, interval, ← mul_assoc,
    show (S : ℝ) / R * (S : ℝ)⁻¹ = (R : ℝ)⁻¹ by field_simp, hsum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ ∑ j ∈ range (i + S), f j := by
      rw [sum_range_add]
      exact le_add_of_nonneg_left (sum_nonneg fun j _ => hf j)
    _ ≤ ∑ j ∈ range R, f j := sum_le_sum_of_subset_of_nonneg (range_mono hi)
      (fun j _ _ => hf j)

/-- If the ideal label v differs from the actual label u by an allowed
interval offset at every positive-mass outcome, the noisy actual law
retains all but a small fraction of the ideal entropy. -/
theorem noisy_push_bound {p : Ω → ℝ} (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (u v : Ω → α) (B : α) (hS : 0 < S) (hSR : S ≤ R)
    (hmove : ∀ i, 0 < p i → ∃ k : ℕ, k + S ≤ R ∧ u i + k • B = v i) :
    ent (push p v) ≤ ent (convolve (push p u) (interval B R)) +
      (1 - (S : ℝ) / R) * log (Fintype.card α) := by
  have hR := hS.trans_le hSR
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  have hd (y : α) : (S : ℝ) / R * convolve (push p v) (interval B S) y ≤
      convolve (push p u) (interval B R) y := by
    rw [convolve_push, convolve_push, mul_sum]
    refine sum_le_sum fun i _ => ?_
    rcases (hp i).eq_or_lt with hi | hi
    · simp [← hi]
    obtain ⟨k, hk, he⟩ := hmove i hi
    rw [mul_left_comm, ← he, ← sub_sub]
    exact mul_le_mul_of_nonneg_left (interval_clip B hS hk _) hi.le
  refine (ent_convolve_interval_ge (push_nonneg hp v) B hS).trans
    (ent_domination (convolve_nonneg (push_nonneg hp v) (interval_nonneg B S)) ?_ ?_
      (by positivity) ((div_le_one hR').mpr (by exact_mod_cast hSR)) hd)
  · rw [sum_convolve, sum_interval B hS, sum_push, hs, one_mul]
  · rw [sum_convolve, sum_interval B hR, sum_push, hs, one_mul]

end FourRoute.Smooth
end
