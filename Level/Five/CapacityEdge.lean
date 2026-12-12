module

public import Level.Five.CapacityMax

/-!
# Entropy-optimal edges

A positive entry in an optimal transport goes to a least-mass neighbor.
Otherwise part of that entry can be moved to the lighter column. Strict
concavity applies to the two resulting mixtures, including when one
column initially has zero mass.
-/

@[expose] public section
namespace FourRoute
open Finset Real

variable {α : Type*} [Fintype α] {R : α → α → Prop} {p q : α → ℝ} {T : α → α → ℝ}

private theorem gain_pair {a b d : ℝ} (hb : 0 ≤ b) (hd : 0 < d) (hlt : d < a - b) :
    negMulLog a + negMulLog b < negMulLog (a - d) + negMulLog (b + d) := by
  have hab : b < a := sub_pos.mp (hd.trans hlt)
  let t := d / (a - b)
  have ht : 0 < t := div_pos hd (sub_pos.mpr hab)
  have ht1 : t < 1 := (div_lt_one (sub_pos.mpr hab)).mpr hlt
  have ht' : 0 < 1 - t := sub_pos.mpr ht1
  have ha : a ∈ Set.Ici (0 : ℝ) := hb.trans hab.le
  have hb' : b ∈ Set.Ici (0 : ℝ) := hb
  have h₁ := strictConcaveOn_negMulLog.2 ha hb' hab.ne' ht' ht (by ring)
  have h₂ := strictConcaveOn_negMulLog.2 hb' ha hab.ne ht' ht (by ring)
  simp only [smul_eq_mul] at h₁ h₂
  have he : t * (a - b) = d := div_mul_cancel₀ d (sub_pos.mpr hab).ne'
  rw [show (1 - t) * a + t * b = a - d by linarith only [he]] at h₁
  rw [show (1 - t) * b + t * a = b + d by linarith only [he]] at h₂
  linarith only [h₁, h₂]

private theorem gain_columns {y z : α} (hyz : y ≠ z) {d : ℝ} (hd : 0 < d)
    (hlt : d < q y - q z) (hz : 0 ≤ q z) (q' : α → ℝ)
    (hy' : q' y = q y - d) (hz' : q' z = q z + d)
    (hfix : ∀ j, j ≠ y → j ≠ z → q' j = q j) : ent q < ent q' := by
  classical
  let δ := fun j => negMulLog (q' j) - negMulLog (q j)
  have hsum : ent q' - ent q = δ y + δ z := by
    unfold ent
    rw [← sum_sub_distrib]
    change ∑ j, δ j = _
    have hδ (j : α) : δ j = (if j = y then δ y else 0) + (if j = z then δ z else 0) := by
      by_cases jy : j = y
      · subst j
        simp [hyz]
      by_cases jz : j = z
      · subst j
        simp [hyz.symm]
      simp [δ, jy, jz, hfix j jy jz]
    exact (sum_congr rfl (fun j _ => hδ j)).trans (by simp [sum_add_distrib])
  apply sub_pos.mp
  rw [hsum]
  dsimp only [δ]
  rw [hy', hz']
  linarith only [gain_pair hz hd hlt]

/-- A positive transfer must land on a least-mass neighbor of its input. -/
theorem EntOptimal.min_on_support (ho : EntOptimal R p q) (ht : Transport R p q T)
    {x y z : α} (hy : 0 < T x y) (hz : R x z) : q y ≤ q z := by
  classical
  by_contra! hlt
  have hyz : y ≠ z := fun h => hlt.ne (congrArg q h.symm)
  let d := min (T x y) ((q y - q z) / 2)
  have hd : 0 < d := lt_min hy (half_pos (sub_pos.mpr hlt))
  have hd₁ : d ≤ T x y := min_le_left _ _
  have hd₂ : d < q y - q z :=
    (min_le_right _ _).trans_lt (half_lt_self (sub_pos.mpr hlt))
  let δ := fun j => (if j = z then d else 0) - (if j = y then d else 0)
  let T' := fun i j => T i j + if i = x then δ j else 0
  let q' := fun j => q j + δ j
  have hT' : Transport R p q' T' := by
    constructor
    · intro i j
      by_cases hi : i = x
      · subst i
        by_cases hj : j = y
        · subst j
          simp only [T', δ, ↓reduceIte, ite_eq_right hyz]
          linarith only [hd₁]
        · simp only [T', δ, ↓reduceIte, ite_eq_right hj, sub_zero]
          exact add_nonneg (ht.nonneg _ _) (by split <;> first | exact hd.le | exact le_rfl)
      · simpa only [T', ite_eq_right hi, add_zero] using ht.nonneg i j
    · intro i
      by_cases hi : i = x
      · simp [T', hi, δ, sum_add_distrib, sum_sub_distrib, ht.row]
      · simp [T', hi, ht.row]
    · intro j
      simp [T', q', sum_add_distrib, ht.col]
    · intro i j hij
      by_cases hi : i = x
      · subst i
        have hjy : j ≠ y := fun h => hij (h.symm ▸ ht.positive_edge hy)
        have hjz : j ≠ z := fun h => hij (h.symm ▸ hz)
        simp [T', δ, ht.support x j hij, hjy, hjz]
      · simp [T', hi, ht.support i j hij]
  have hgain : ent q < ent q' := by
    refine gain_columns hyz hd hd₂ (ht.output_nonneg z) q' ?_ ?_ ?_
    · simp [q', δ, hyz, sub_eq_add_neg]
    · simp [q', δ, hyz.symm]
    · intro j hjy hjz
      simp [q', δ, hjy, hjz]
  exact hgain.not_ge (ho q' T' hT')

/-- The minimum column mass at each input. A row of positive mass sees
a strictly positive minimum. -/
theorem EntOptimal.exists_minimum (ho : EntOptimal R p q) (ht : Transport R p q T)
    (hR : ∀ x, ∃ y, R x y) :
    ∃ f : α → ℝ, (∀ x, 0 ≤ f x) ∧ (∀ x, 0 < p x → 0 < f x) ∧
      (∀ x y, R x y → f x ≤ q y) ∧ (∀ x y, 0 < T x y → f x = q y) := by
  classical
  have hm (x : α) : ∃ y, R x y ∧ ∀ z, R x z → q y ≤ q z := by
    obtain ⟨w, hw⟩ := hR x
    obtain ⟨y, hy, hmin⟩ := exists_min_image (univ.filter (R x)) q
      ⟨w, mem_filter.mpr ⟨mem_univ _, hw⟩⟩
    exact ⟨y, (mem_filter.mp hy).2, fun z hz => hmin z (mem_filter.mpr ⟨mem_univ _, hz⟩)⟩
  choose g hg hmin using hm
  have he (x y : α) (hxy : 0 < T x y) : q (g x) = q y :=
    le_antisymm (hmin x y (ht.positive_edge hxy)) (ho.min_on_support ht hxy (hg x))
  refine ⟨fun x => q (g x), fun _ => ht.output_nonneg _, ?_, hmin, he⟩
  intro x hx
  obtain ⟨y, hy⟩ := ht.exists_pos hx
  change 0 < q (g x)
  rw [he x y hy]
  exact hy.trans_le (ht.le_col x y)

end FourRoute
end
