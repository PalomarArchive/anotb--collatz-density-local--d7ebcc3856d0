module

public import Level.Five.KrawError
import Mathlib.Algebra.Field.GeomSum

/-!
# The three intermediate cut prices

For the slope 41/40 the geometric sum in the first-moment error
collapses to a difference of rational powers. Rational upper and
lower bounds for the roots in the count price are checked by squaring.
-/

@[expose] public section
namespace CollatzLocal.Five.Kraw
open CollatzPosDens.Level.FixedTime CrestCount

theorem B_at_t (M : ℕ) :
    B M (41 / 40) = 902 / 7 * ((163 / 160 : ℝ) ^ M - (81 / 80) ^ M) := by
  have hp : p (41 / 40) = 41 / 81 := by norm_num [p]
  have hz : Z (41 / 40) = 81 / 80 := by norm_num [Z]
  rw [B, hp, hz, show (1 / 2 + 41 / 81 : ℝ) = 163 / 162 by norm_num,
    geom_sum_eq (by norm_num : (163 / 162 : ℝ) ≠ 1),
    show (163 / 160 : ℝ) = 81 / 80 * (163 / 162) by norm_num, mul_pow]
  ring

private theorem price_le (M r : ℕ) (R P Q A : ℝ) (hR : 0 ≤ R) (hR' : R < 1)
    (hP : 0 < P) (hQ : 0 ≤ Q)
    (hr : 3 * (r : ℝ) / (2 * M - 3) ≤ R ^ 2)
    (hp : P ^ 4 ≤ (M : ℝ) ^ 3) (hq : Tilt.J (41 / 40) ^ M ≤ Q ^ 2)
    (ha : 0.381 / P / (1 - R) * Q ≤ A) :
    L M (r + 1) * Real.sqrt (Tilt.J (41 / 40) ^ M) ≤ A := by
  have hr' : ratio M r ≤ R := Real.sqrt_le_iff.mpr ⟨hR, hr⟩
  have hp' : P ≤ Real.sqrt (Real.sqrt ((M : ℝ) ^ 3)) := by
    apply Real.le_sqrt_of_sq_le
    apply Real.le_sqrt_of_sq_le
    rw [← pow_mul]
    exact hp
  have hq' := Real.sqrt_le_iff.mpr ⟨hQ, hq⟩
  rw [L, Nat.add_sub_cancel]
  have hd := sub_pos.mpr hR'
  have h₁ := div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 0.381) hP hp')
    (sub_nonneg.mpr (hr'.trans hR'.le))
  have h₂ := div_le_div_of_nonneg_left (by positivity : 0 ≤ 0.381 / P) hd (sub_le_sub_left hr' 1)
  exact (mul_le_mul (h₁.trans h₂) hq' (Real.sqrt_nonneg _) (by positivity)).trans ha

/-- An admissible suffix length M, depth r + 1 and the two price bounds. -/
structure IntermediateCut (M r : ℕ) (A E : ℝ) : Prop where
  size : 63 ≤ M
  depth : 2 ≤ r
  period : M < 2 ^ (r - 1)
  ratio_lt : 3 * r < 2 * M - 3
  count : L M (r + 1) * Real.sqrt (Tilt.J (41 / 40) ^ M) ≤ A
  error : B M (41 / 40) ≤ E

theorem cut63 : IntermediateCut 63 7 0.0645 134 := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, ?_⟩
  · apply price_le 63 7 0.4132 22.36 2.219 <;> norm_num [Tilt.J]
  · rw [B_at_t]; norm_num

theorem cut126 : IntermediateCut 126 8 0.0724 723 := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, ?_⟩
  · apply price_le 126 8 0.3105 37.6 4.924 <;> norm_num [Tilt.J]
  · rw [B_at_t]; norm_num

theorem cut158 : IntermediateCut 158 9 0.0894 1509 := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, ?_⟩
  · apply price_le 158 9 0.2938 44.56 7.381 <;> norm_num [Tilt.J]
  · rw [B_at_t]; norm_num

/-- Apply a table entry to an arbitrary fixed binary prefix. -/
theorem IntermediateCut.suffix {M r : ℕ} {A E : ℝ} (h : IntermediateCut M r A E)
    {b : ZMod (2 ^ (r + 1))} (hb : IsUnit b) {a c : ℝ} (ha : |a| ≤ 22 / 7) (hc : 0 ≤ c)
    (w : BWord) {f : ℕ → ℂ} (hf : ∀ l, l ≤ M → ‖f l‖ ≤ c * (41 / 40) ^ (ones w + l)) :
    ‖fullSuffix M r b a w f‖ ≤ c * (41 / 40) ^ ones w *
      (A + E * 3 ^ ones w / 2 ^ w.length) := by
  refine (fullSuffix_le h.size h.depth h.period h.ratio_lt hb ha hc
    (by norm_num : (1 : ℝ) ≤ 41 / 40) w hf).trans ?_
  exact mul_le_mul_of_nonneg_left (add_le_add h.count
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h.error (by positivity))
      (by positivity))) (by positivity)

end CollatzLocal.Five.Kraw
end
