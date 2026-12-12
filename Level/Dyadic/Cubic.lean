module

public import Level.Dyadic.Discount

/-!
# Cubic decay at primitive ternary frequencies

The same finite comparison raises the exponent successively from
zero to one, two and three. There is no table of conductor values.
-/

@[expose] public section
namespace CollatzLocal.Binary
open Finset CollatzPosDens

def PowerEstimate (A : ℕ) (D : ℝ) : Prop :=
  ∀ s : ℕ, 0 < s → ∀ x : ResidueGroup s, IsUnit x →
    (s:ℝ)^A * ‖refLawDft s x‖ ≤ D

private lemma charge {A s : ℕ} {M D : ℝ} (h : D < (s : ℝ) ^ A * M)
    (hD : ((2 : ℝ) ^ 18) ^ A ≤ D) (hM : 0 ≤ M)
    (hs : 2 ^ (8 + 10 * A) < s) (hA : 1 ≤ A) (hA' : A ≤ 3) :
    1 ≤ ((s:ℝ)/2^18)^3*M := by
  have hs' : (2:ℝ)^18 < s := by
    exact_mod_cast (lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
      (show 18 ≤ 8+10*A by omega)) hs)
  have h1 : 1 ≤ (s:ℝ)/2^18 := (le_div_iff₀ (by positivity)).mpr (by linarith)
  apply le_trans _ (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h1 hA') hM)
  rw [div_pow,div_mul_eq_mul_div,le_div_iff₀ (by positivity),_root_.one_mul]
  exact hD.trans h.le

private lemma promote {a : ℕ} {D E : ℝ} (ha : a + 1 ≤ 3) (hD : 0 ≤ D)
    (hE : (2 : ℝ) ^ (8 + 10 * (a + 1)) * D ≤ E) (hE' : ((2 : ℝ) ^ 18) ^ (a + 1) ≤ E)
    (prev : PowerEstimate a D) : PowerEstimate (a+1) E := by
  classical
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro hs x hx
    let W := (univ : Finset (ResidueGroup s)).filter IsUnit
    obtain ⟨z,hz,hmax⟩ := exists_max_image W (fun y => ‖refLawDft s y‖)
      ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
    have hu : IsUnit z := (mem_filter.mp hz).2
    apply (mul_le_mul_of_nonneg_left (hmax x (mem_filter.mpr ⟨mem_univ _,hx⟩))
      (by positivity : (0:ℝ) ≤ (s:ℝ)^(a+1))).trans
    by_contra! he
    have hl : 2^(8+10*(a+1)) < s := by
      by_contra! hlo
      have hle : (s:ℝ) ≤ 2^(8+10*(a+1)) := by exact_mod_cast hlo
      have h1 := mul_le_mul_of_nonneg_left (prev s hs z hu) (Nat.cast_nonneg (α:=ℝ) s)
      rw [← _root_.mul_assoc, ← pow_succ'] at h1
      exact he.not_ge (h1.trans ((mul_le_mul_of_nonneg_right hle hD).trans hE))
    have hp : Peak s (a+1) ‖refLawDft s z‖ := by
      intro r hr hrs y hy
      rcases hrs.eq_or_lt with rfl | hlt
      · exact mul_le_mul_of_nonneg_left (hmax y (mem_filter.mpr ⟨mem_univ _,hy⟩))
          (by positivity)
      exact (ih _ hlt hr y hy).trans he.le
    exact discount hu (by omega) ha hl hp (charge he hE' (norm_nonneg _) hl (by omega) ha)

theorem cubic_estimate : PowerEstimate 3 (2^84) := by
  have base : PowerEstimate 0 1 := by
    intro s _ x _
    simpa using norm_refLawDft_le_one s x
  have one : PowerEstimate 1 (2^18) :=
    promote (by decide) (by norm_num) (by norm_num) (by norm_num) base
  have two : PowerEstimate 2 (2^46) :=
    promote (by decide) (by norm_num) (by norm_num) (by norm_num) one
  exact promote (by decide) (by norm_num) (by norm_num) (by norm_num) two

theorem cubic (s : ℕ) (hs : 0 < s) (x : ResidueGroup s) (hx : IsResidueUnit x) :
    ‖refLawDft s x‖ ≤ (2:ℝ)^84/(s:ℝ)^3 := by
  apply (le_div_iff₀' (by positivity : 0 < (s:ℝ)^3)).mpr
  exact cubic_estimate s hs x ((isResidueUnit_iff_isUnit hs x).mp hx)

end CollatzLocal.Binary
end
