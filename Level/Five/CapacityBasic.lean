module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Finite entropy and transports supported on a relation

The entries of a transport are joint masses. Its row and column sums
are the input and output laws. Entropy uses natural logarithms and the
continuous extension of minus x log x at zero.
-/

@[expose] public section
namespace FourRoute
open Finset Real

variable {α : Type*} [Fintype α]

noncomputable def ent (p : α → ℝ) : ℝ := ∑ x, negMulLog (p x)

structure Transport (R : α → α → Prop) (p q : α → ℝ) (T : α → α → ℝ) : Prop where
  nonneg : ∀ x y, 0 ≤ T x y
  row : ∀ x, ∑ y, T x y = p x
  col : ∀ y, ∑ x, T x y = q y
  support : ∀ x y, ¬ R x y → T x y = 0

/-- The set inequality required of the three-mark move relation. -/
def Expands (R : α → α → Prop) : Prop :=
  ∀ A B : Finset α, (∀ x ∈ A, ∀ y, R x y → y ∈ B) →
    ((A.card : ℝ) / Fintype.card α) ^ (113 / 125 : ℝ) ≤ (B.card : ℝ) / Fintype.card α

/-- No other admissible transport from p has an output of larger entropy. -/
def EntOptimal (R : α → α → Prop) (p q : α → ℝ) : Prop :=
  ∀ (q' : α → ℝ) (T' : α → α → ℝ), Transport R p q' T' → ent q' ≤ ent q

namespace Transport

variable {R : α → α → Prop} {p q : α → ℝ} {T : α → α → ℝ}

theorem output_nonneg (h : Transport R p q T) (y : α) : 0 ≤ q y := by
  rw [← h.col y]
  exact sum_nonneg fun x _ => h.nonneg x y

theorem output_sum (h : Transport R p q T) (hs : ∑ x, p x = 1) : ∑ y, q y = 1 := by
  simp_rw [← h.col]
  rw [sum_comm]
  simp_rw [h.row]
  exact hs

theorem le_col (h : Transport R p q T) (x y : α) : T x y ≤ q y := by
  rw [← h.col y]
  exact single_le_sum (fun i _ => h.nonneg i y) (mem_univ x)

theorem le_row (h : Transport R p q T) (x y : α) : T x y ≤ p x := by
  rw [← h.row x]
  exact single_le_sum (fun j _ => h.nonneg x j) (mem_univ y)

theorem positive_edge (h : Transport R p q T) {x y : α} (hxy : 0 < T x y) : R x y := by
  by_contra hn
  exact hxy.ne' (h.support x y hn)

theorem exists_pos (h : Transport R p q T) {x : α} (hx : 0 < p x) : ∃ y, 0 < T x y := by
  by_contra! hn
  have he : ∑ y, T x y ≤ 0 := sum_nonpos fun y _ => hn y
  exact hx.not_ge ((h.row x).symm.le.trans he)

end Transport

theorem continuous_ent : Continuous (ent : (α → ℝ) → ℝ) := by
  unfold ent
  exact continuous_finsetSum _ fun x _ => continuous_negMulLog.comp (continuous_apply x)

private theorem gibbs_term {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a → 0 < b) :
    negMulLog a - (-a * log b) ≤ b - a := by
  rcases ha.eq_or_lt with h | h
  · simpa [← h] using hb
  have hg := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos (hab h) h)) ha
  rw [log_div (hab h).ne' h.ne', mul_sub a (b / a), show a * (b / a) = b by field_simp] at hg
  rw [negMulLog_def]
  linarith only [hg]

/-- Gibbs' inequality with a comparison law of total mass at most one. -/
theorem ent_le_cross {p r : α → ℝ} (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1)
    (hr : ∀ x, 0 ≤ r x) (ht : ∑ x, r x ≤ 1) (hpr : ∀ x, 0 < p x → 0 < r x) :
    ent p ≤ ∑ x, -p x * log (r x) := by
  have h := sum_le_sum (s := univ) fun x _ => gibbs_term (hp x) (hr x) (hpr x)
  rw [sum_sub_distrib, sum_sub_distrib, hs] at h
  exact sub_nonpos.mp (h.trans (sub_nonpos.mpr ht))

/-- Entropy is bounded by the logarithm of the alphabet size. -/
theorem ent_le_log_card [Nonempty α] (p : α → ℝ) (hp : ∀ x, 0 ≤ p x)
    (hs : ∑ x, p x = 1) : ent p ≤ log (Fintype.card α) := by
  have hn : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  have hr : ∑ _x : α, (Fintype.card α : ℝ)⁻¹ ≤ 1 := by
    rw [sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ hn.ne']
  refine (ent_le_cross (r := fun _ => (Fintype.card α : ℝ)⁻¹) hp hs
    (fun _ => by positivity) hr (fun _ _ => by positivity)).trans_eq ?_
  rw [← sum_mul, sum_neg_distrib, hs, log_inv]
  ring

end FourRoute
end
