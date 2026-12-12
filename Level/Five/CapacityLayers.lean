module

public import Level.Five.CapacityBasic
import Mathlib.Analysis.MeanInequalities

/-!
# From expansion of sets to a power-sum bound

Remove the smallest positive output value from all positive columns,
truncating at zero on the input side. The two corresponding support sets
satisfy the assumed expansion. Minkowski's inequality adds this layer to
the bound for a strictly smaller positive support.
-/

@[expose] public section
namespace FourRoute
open Finset Real

variable {α : Type*} [Fintype α]

private noncomputable def layerNorm (f : α → ℝ) : ℝ :=
  (∑ x, (f x) ^ (125 / 113 : ℝ)) ^ (113 / 125 : ℝ)

private theorem layer_mono {f g : α → ℝ} (hf : ∀ x, 0 ≤ f x) (hfg : ∀ x, f x ≤ g x) :
    layerNorm f ≤ layerNorm g := by
  apply rpow_le_rpow (sum_nonneg fun x _ => rpow_nonneg (hf x) _) _ (by norm_num)
  exact sum_le_sum fun x _ => rpow_le_rpow (hf x) (hfg x) (by norm_num)

private theorem layer_add {f g : α → ℝ} (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) :
    layerNorm (fun x => f x + g x) ≤ layerNorm f + layerNorm g := by
  have h := Lp_add_le_of_nonneg univ (f := f) (g := g)
    (by norm_num : (1 : ℝ) ≤ 125 / 113) (fun x _ => hf x) (fun x _ => hg x)
  rw [show 1 / (125 / 113 : ℝ) = 113 / 125 by norm_num] at h
  exact h

private theorem layer_const (f : α → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    layerNorm (fun x => if 0 < f x then c else 0) =
      (#{x | 0 < f x} : ℝ) ^ (113 / 125 : ℝ) * c := by
  have hw (x : α) : (if 0 < f x then c else 0) ^ (125 / 113 : ℝ) =
      if 0 < f x then c ^ (125 / 113 : ℝ) else 0 := by
    split
    · rfl
    · exact zero_rpow (by norm_num)
  unfold layerNorm
  simp_rw [hw]
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_rpow (by positivity) (by positivity),
    ← rpow_mul hc, show (125 / 113 : ℝ) * (113 / 125) = 1 by norm_num, rpow_one]

variable [Nonempty α] {R : α → α → Prop}

private theorem layer_support (he : Expands R) {f g : α → ℝ}
    (hfg : ∀ x y, R x y → f x ≤ g y) :
    (#{x | 0 < f x} : ℝ) ^ (113 / 125 : ℝ) ≤
      (Fintype.card α : ℝ) ^ (113 / 125 : ℝ) * (#{y | 0 < g y} / (Fintype.card α : ℝ)) := by
  have h := he (univ.filter fun x => 0 < f x) (univ.filter fun y => 0 < g y)
    (fun x hx y hxy => mem_filter.mpr ⟨mem_univ _,
      (mem_filter.mp hx).2.trans_le (hfg x y hxy)⟩)
  rw [div_rpow (by positivity) (by positivity), div_le_iff₀ (by positivity), mul_comm] at h
  exact h

private theorem layer_step (he : Expands R) {f g : α → ℝ} (hf : ∀ x, 0 ≤ f x)
    (hfg : ∀ x y, R x y → f x ≤ g y) {c : ℝ} (hc : 0 ≤ c) :
    layerNorm f ≤ (Fintype.card α : ℝ) ^ (113 / 125 : ℝ) *
      (#{y | 0 < g y} / (Fintype.card α : ℝ)) * c + layerNorm (fun x => max (f x - c) 0) := by
  let a := fun x => if 0 < f x then c else 0
  let b := fun x => max (f x - c) 0
  have ha (x) : 0 ≤ a x := by unfold a; split <;> first | exact hc | exact le_rfl
  have hb (x) : 0 ≤ b x := le_max_right _ _
  have hu (x) : f x ≤ a x + b x := by
    unfold a
    split
    · linarith only [show f x - c ≤ b x from le_max_left _ _]
    · linarith [hb x]
  refine (layer_mono hf hu).trans ((layer_add ha hb).trans (add_le_add_left ?_ _))
  rw [show layerNorm a = _ from layer_const f hc]
  exact mul_le_mul_of_nonneg_right (layer_support he hfg) hc

private theorem layer_bound (hR : ∀ x, ∃ y, R x y) (he : Expands R) (n : ℕ) :
    ∀ f g : α → ℝ, (∀ x, 0 ≤ f x) → (∀ y, 0 ≤ g y) →
      (∀ x y, R x y → f x ≤ g y) → #{y | 0 < g y} ≤ n →
      layerNorm f ≤ (Fintype.card α : ℝ) ^ (113 / 125 : ℝ) *
        ((∑ y, g y) / Fintype.card α) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro f g hf hg hfg hn
    let B := univ.filter fun y => 0 < g y
    by_cases hB : B.Nonempty
    · obtain ⟨z, hz, hmin⟩ := exists_min_image B g hB
      let c := g z
      have hc : 0 < c := (mem_filter.mp hz).2
      let f' := fun x => max (f x - c) 0
      let g' := fun y => max (g y - c) 0
      have hlt : #{y | 0 < g' y} < B.card := by
        apply card_lt_card
        refine ssubset_def.mpr ⟨?_, ?_⟩
        · intro y hy
          have h : 0 < max (g y - c) 0 := (mem_filter.mp hy).2
          rw [lt_max_iff] at h
          exact mem_filter.mpr ⟨mem_univ _, by rcases h with h | h <;> linarith⟩
        · intro h
          have hh : 0 < g' z := (mem_filter.mp (h hz)).2
          simp [g', c] at hh
      have hs : ∑ y, g y = (B.card : ℝ) * c + ∑ y, g' y := by
        have hsplit (y) : g y = (if 0 < g y then c else 0) + g' y := by
          by_cases hy : 0 < g y
          · have hle : c ≤ g y := hmin y (mem_filter.mpr ⟨mem_univ _, hy⟩)
            rw [ite_eq_left hy, show g' y = g y - c from max_eq_left (sub_nonneg.mpr hle)]
            ring
          · have hzero := le_antisymm (le_of_not_gt hy) (hg y)
            simp [g', hzero, max_eq_right (neg_nonpos.mpr hc.le)]
        refine (sum_congr rfl (fun y _ => hsplit y)).trans ?_
        rw [sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul]
      have hrec := ih _ (hlt.trans_le hn) f' g' (fun _ => le_max_right _ _)
        (fun _ => le_max_right _ _) (fun x y hxy =>
          max_le_max (sub_le_sub_right (hfg x y hxy) c) le_rfl) le_rfl
      refine (layer_step he hf hfg hc.le).trans ((add_le_add_right hrec _).trans_eq ?_)
      rw [hs]
      unfold B
      ring
    · have hz (y) : g y = 0 := by
        refine le_antisymm (le_of_not_gt ?_) (hg y)
        exact fun hy => hB ⟨y, mem_filter.mpr ⟨mem_univ _, hy⟩⟩
      have hfz (x) : f x = 0 := by
        obtain ⟨y, hy⟩ := hR x
        exact le_antisymm ((hfg x y hy).trans_eq (hz y)) (hf x)
      simp [layerNorm, hfz, hz, zero_rpow (by norm_num : (125 / 113 : ℝ) ≠ 0),
        zero_rpow (by norm_num : (113 / 125 : ℝ) ≠ 0)]

/-- If f at each input is bounded by all its neighbors' output masses,
its rescaled power is a subprobability law. -/
theorem Expands.power_sum (he : Expands R) (hR : ∀ x, ∃ y, R x y)
    {f g : α → ℝ} (hf : ∀ x, 0 ≤ f x) (hg : ∀ y, 0 ≤ g y)
    (hgs : ∑ y, g y = 1) (hfg : ∀ x y, R x y → f x ≤ g y) :
    ∑ x, ((Fintype.card α : ℝ) * f x) ^ (125 / 113 : ℝ) / Fintype.card α ≤ 1 := by
  let n := (Fintype.card α : ℝ)
  have hn : 0 < n := by unfold n; exact_mod_cast Fintype.card_pos
  have ht := layer_bound hR he _ (fun x => n * f x) (fun y => n * g y)
    (fun x => mul_nonneg hn.le (hf x)) (fun y => mul_nonneg hn.le (hg y))
    (fun x y h => mul_le_mul_of_nonneg_left (hfg x y h) hn.le) le_rfl
  have hnorm : layerNorm (fun x => n * f x) ≤ n ^ (113 / 125 : ℝ) := by
    rw [← mul_sum, hgs, mul_one, div_self hn.ne', mul_one] at ht
    exact ht
  rw [← sum_div, div_le_one hn]
  exact (rpow_le_rpow_iff (sum_nonneg fun x _ => rpow_nonneg (mul_nonneg hn.le (hf x)) _)
    hn.le (by norm_num : (0 : ℝ) < 113 / 125)).mp hnorm

end FourRoute
end
