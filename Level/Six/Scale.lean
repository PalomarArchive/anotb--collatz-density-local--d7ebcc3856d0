module

public import Level.Six.Excess

/-!
# Excess over an arbitrary range of conductors

Decompose only neighboring levels. Pulling a test back to a larger
residue group preserves its mean, so the excesses of two adjacent
ranges add with their respective thresholds.
-/

@[expose] public section

namespace CollatzPosDens

open Level.FixedTime

/-- The unmarked two-norm estimate at neighboring levels. -/
def Band6 : Prop :=
  ∀ {a b : ℕ}, 54000000 ≤ a → ∀ hab : a ≤ b, 100 * b ≤ 106 * a →
    ∃ g f : ResidueGroup b → ℝ,
      (∀ y, refDensity b y - refDensity a (residueReduction hab y) = g y + f y) ∧
      residueAvg b (fun y => g y ^ 2) ≤ (0.000008 / ((a : ℝ) / 54000000) ^ 2) ^ 2 ∧
      residueAvg b (fun y => |f y|) ≤ 18 / (b : ℝ) ^ 2

private theorem scale_gap {x y z d η u v : ℝ} (huv : u + v ≤ η) (hd : 0 ≤ d) :
    max (|x - z| - η * d) 0 ≤ max (|y - z| - u * d) 0 + max (|x - y| - v * d) 0 := by
  apply max_le
  · calc
      _ ≤ (|y - z| - u * d) + (|x - y| - v * d) := by
        linarith only [abs_sub_le x y z, mul_le_mul_of_nonneg_right huv hd]
      _ ≤ _ := add_le_add (le_max_left _ _) (le_max_left _ _)
  · exact add_nonneg (le_max_right _ _) (le_max_right _ _)

private theorem scale_triangle {a r b : ℕ} (har : a ≤ r) (hrb : r ≤ b)
    (c : ℕ) {η u v : ℝ} (huv : u + v ≤ η) :
    residueAvg (b + c) (refExcess (har.trans hrb) c η) ≤
      residueAvg (r + c) (refExcess har c u) + residueAvg (b + c) (refExcess hrb c v) := by
  rw [← residueAvg_comp_residueReduction (Nat.add_le_add_right hrb c) (refExcess har c u),
    ← residueAvg_add]
  refine residueAvg_mono fun y => ?_
  simp only [Function.comp_apply, refExcess, residueReduction_residueReduction]
  exact scale_gap huv (refDensity_nonneg _ _)

private theorem scale_local_cost {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    (0.000008 / (x / 54000000) ^ 2) ^ 2 / (4 * (0.004 / (x / 54000000) ^ 2)) +
      18 / y ^ 2 ≤ 0.00000000401 / (x / 54000000) ^ 2 := by
  have he : 18 / y ^ 2 ≤ 18 / x ^ 2 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ hx.le hxy 2)
  refine (add_le_add le_rfl he).trans ?_
  field_simp
  norm_num

private theorem scale_near (h : Band6) {a b : ℕ} (ha : 54000000 ≤ a)
    (hab : a ≤ b) (hw : 100 * b ≤ 106 * a) (c : ℕ) :
    residueAvg (b + c) (refExcess hab c (0.004 / ((a : ℝ) / 54000000) ^ 2)) ≤
      0.00000000401 / ((a : ℝ) / 54000000) ^ 2 := by
  obtain ⟨g, f, hdec, hg, hf⟩ := h ha hab hw
  have ha' : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  have hη : 0 < 0.004 / ((a : ℝ) / 54000000) ^ 2 := by positivity
  exact (excess_avg_le hab c hη g f hdec hg hf).trans
    (scale_local_cost ha' (by exact_mod_cast hab))

/-- The same geometric comparison works for the threshold and the mean error. -/
private theorem scale_cost {s t m M : ℝ} (hs : 0 < s) (hst : 1059 * s ≤ 1000 * t)
    (hM : 0 ≤ M) (hm : 1000 * m ≤ 106 * M) :
    m / s ^ 2 + M / t ^ 2 ≤ M / s ^ 2 := by
  have ht : 0 < t := by linarith only [hs, hst]
  have h : M / t ^ 2 ≤ (M - m) / s ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hsq := pow_le_pow_left₀ (by positivity) hst 2
    linarith only [mul_le_mul_of_nonneg_left hsq hM,
      mul_le_mul_of_nonneg_right hm (sq_nonneg t), mul_nonneg hM (sq_nonneg t)]
  calc
    _ ≤ m / s ^ 2 + (M - m) / s ^ 2 := add_le_add le_rfl h
    _ = _ := by rw [← add_div]; ring

/-- A uniform excess bound at every upper precision and every common shift. -/
theorem scale6 (h : Band6) {a b : ℕ} (ha : 54000000 ≤ a) (hab : a ≤ b) (c : ℕ) :
    residueAvg (b + c) (refExcess hab c (0.038 / ((a : ℝ) / 54000000) ^ 2)) ≤
      0.000000038 / ((a : ℝ) / 54000000) ^ 2 := by
  induction d : b - a using Nat.strong_induction_on generalizing a with
  | _ n ih =>
    by_cases hw : 100 * b ≤ 106 * a
    · have hη : 0.004 / ((a : ℝ) / 54000000) ^ 2 ≤ 0.038 / ((a : ℝ) / 54000000) ^ 2 :=
        div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)
      refine le_trans ?_ ((scale_near h ha hab hw c).trans
        (div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)))
      refine residueAvg_mono fun y => ?_
      exact max_le_max (sub_le_sub le_rfl (mul_le_mul_of_nonneg_right hη
        (refDensity_nonneg _ _))) le_rfl
    · set r := 106 * a / 100
      have har : a < r := by omega
      have hrb : r ≤ b := by omega
      have hl := scale_near h ha har.le (by omega) c
      have hu := ih (b - r) (by omega) (ha.trans har.le) hrb rfl
      have ha' : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
      have hs : 0 < (a : ℝ) / 54000000 := by positivity
      have hst : 1059 * ((a : ℝ) / 54000000) ≤ 1000 * ((r : ℝ) / 54000000) := by
        have hr : 1059 * (a : ℝ) ≤ 1000 * (r : ℝ) := by
          exact_mod_cast (show 1059 * a ≤ 1000 * r by omega)
        linarith only [hr]
      exact (scale_triangle har.le hrb c
        (scale_cost (m := 0.004) (M := 0.038) hs hst (by norm_num) (by norm_num))).trans
        ((add_le_add hl hu).trans (scale_cost hs hst (by norm_num) (by norm_num)))

end CollatzPosDens
end
