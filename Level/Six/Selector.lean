module

public import Level.Six.SelectorMass
public import Level.Six.Seed

/-!
# Selecting the initial cylinder for nine-letter routing

Use both first-generation masses on the group at the upper end of the
two-block count window. Their difference after charging a quarter of the
coarser mass has mean at least 0.657225 on the cylinder. Counting its
values at least 0.6 gives a dense predicate in the digit-two fiber.
-/

@[expose] public section
open Finset

namespace CollatzPosDens.Level.FixedTime

open Sched
open Route (P fiber)

namespace Selector6

variable {q : ℕ}

/-- Counting above threshold, first relative to the entire ternary group. -/
private theorem cylinder_count (hq : 8 ≤ q) (f : ResidueGroup q → ℝ)
    (hm : 0.657225 ≤ 3 ^ 8 * residueAvg q f)
    (hs : ∀ y, residueReduction hq y ≠ r6275 → f y = 0)
    (hu : ∀ y, f y ≤ 140000) :
    3 ^ q ≤ 2 ^ 36 *
      #{y : ResidueGroup q | residueReduction hq y = r6275 ∧ 0.6 ≤ f y} := by
  let F := univ.filter (fun y : ResidueGroup q => residueReduction hq y = r6275)
  let S := F.filter (fun y => 0.6 ≤ f y)
  have he : (3 : ℝ)^q = 3 ^ 8 * (F.card : ℝ) := by
    have hc : F.card = 3 ^ (q - 8) := card_filter_residueReduction_eq hq r6275
    rw [hc, Nat.cast_pow, Nat.cast_ofNat, ← pow_add, Nat.add_sub_of_le hq]
  have hsum : ∑ y ∈ F, f y = ∑ y, f y := by
    apply sum_filter_of_ne
    intro y _ hy
    exact of_not_not (fun h => hy (hs y h))
  have htot : 0.657225 * (3 : ℝ)^q ≤ 3 ^ 8 * ∑ y, f y := by
    rw [residueAvg_def, ← div_eq_inv_mul, ← mul_div_assoc, le_div_iff₀ (by positivity)] at hm
    exact hm
  have hb : ∑ y, f y ≤ (F.card : ℝ) * 0.6 + (S.card : ℝ) * 140000 := by
    rw [← hsum]
    calc
      _ ≤ ∑ y ∈ F, (0.6 + if 0.6 ≤ f y then (140000 : ℝ) else 0) := by
        refine sum_le_sum fun y _ => ?_
        split <;> linarith [hu y]
      _ = _ := by
        rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have h : (3 : ℝ)^q ≤ 2^36 * (S.card : ℝ) := by
    linarith only [he, htot, hb, Nat.cast_nonneg (α := ℝ) S.card]
  have hc : 3 ^ q ≤ 2 ^ 36 * S.card := by exact_mod_cast h
  simpa only [S, F, filter_filter] using hc

/-- The low digit is two. Division of the least representative by three
therefore gives an injective coordinate on the supporting cylinder. -/
private theorem cylinder_digit (hq : 8 ≤ q) (y : ResidueGroup q)
    (hy : residueReduction hq y = r6275) :
    ((2 + 3 * (((y.val / 3 : ℕ) : ZMod (P q)).val : ℤ) : ℤ) : ResidueGroup q) = y := by
  have hcut : 3 ^ q = 3 * P q := by
    unfold P
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ q)]
  have hlt : y.val < 3 * P q := (ZMod.val_lt y).trans_eq hcut
  have hval : y.val % 3 ^ 8 = 6275 := by
    rw [← val_residueReduction hq, hy, r6275, dyadicRed_intCast]
    rw [Int.cast_ofNat]
    decide
  norm_num at hval
  rw [ZMod.val_natCast_of_lt (by omega : y.val / 3 < P q)]
  have he : (2 : ℤ) + 3 * (↑(y.val / 3) : ℤ) = y.val := by omega
  rw [he, Int.cast_natCast, ZMod.natCast_zmod_val]

private theorem dense_fiber (hq : 8 ≤ q) (f : ResidueGroup q → ℝ)
    (hm : 0.657225 ≤ 3 ^ 8 * residueAvg q f)
    (hs : ∀ y, residueReduction hq y ≠ r6275 → f y = 0)
    (hu : ∀ y, f y ≤ 140000) :
    P q ≤ 2 ^ 45 * (fiber q (fun t => 0.6 ≤ f (t : ResidueGroup q)) 2).card := by
  classical
  let S := univ.filter (fun y : ResidueGroup q => residueReduction hq y = r6275 ∧ 0.6 ≤ f y)
  let g := fun y : ResidueGroup q => ((y.val / 3 : ℕ) : ZMod (P q))
  have hg (y) (hy : y ∈ S) : ((2 + 3 * ((g y).val : ℤ) : ℤ) : ResidueGroup q) = y :=
    cylinder_digit hq y (mem_filter.mp hy).2.1
  have hcard : S.card ≤ (fiber q (fun t => 0.6 ≤ f (t : ResidueGroup q)) 2).card := by
    refine card_le_card_of_injOn g ?_ ?_
    · intro y hy
      simp only [fiber, mem_coe, mem_filter, mem_univ, true_and, hg y hy]
      exact (mem_filter.mp hy).2.2
    · intro y hy z hz he
      have h := hg y hy
      rw [he, hg z hz] at h
      exact h.symm
  have hp : P q ≤ 3 ^ q := Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
  exact hp.trans ((cylinder_count hq f hm hs hu).trans (Nat.mul_le_mul (by decide) hcard))

private theorem select {σ : Sched} (hσ : σ.Engine6) (hq : 8 ≤ q)
    (hl : σ.dmaxF 0 ≤ q) (hp : 3 ^ q * 2 ^ 40 ≤ 2 ^ σ.S 0)
    (hm : 8763 / 10000 ≤ 3 ^ 8 * bmass σ.F0)
    (hb : (3 / 4 + 2 ^ (-39 : ℤ) : ℝ) * σ.W 0 ≤ 140000) :
    ∃ G : ℤ → Prop, NineRoute.Stable q G ∧ P q ≤ 2 ^ 45 * (fiber q G 2).card ∧
      ∀ t : ℕ, G t → 0.6 + σ.varMass 0 (σ.dmaxF 0) t / 4 ≤ σ.varMass 0 q t := by
  let f := fun y => σ.firstMass6 q q y - σ.firstMass6 q (σ.dmaxF 0) y / 4
  have hmean : 0.657225 ≤ 3 ^ 8 * residueAvg q f := by
    have havg : residueAvg q f = bmass σ.F0 - bmass σ.F0 / 4 := by
      calc
        _ = residueAvg q (σ.firstMass6 q q) -
            residueAvg q (σ.firstMass6 q (σ.dmaxF 0)) / 4 := by
          simp only [f, residueAvg_def, sum_sub_distrib, ← sum_div]
          ring
        _ = _ := by rw [firstMass6_mean hl le_rfl, firstMass6_mean le_rfl hl]
    rw [havg]
    linarith only [hm]
  have hs (y : ResidueGroup q) (hy : residueReduction hq y ≠ r6275) : f y = 0 := by
    unfold f
    rw [firstMass6_support hl le_rfl hq y hy, firstMass6_support le_rfl hl hq y hy]
    norm_num
  have hu (y : ResidueGroup q) : f y ≤ 140000 := by
    exact (sub_le_self _ (div_nonneg (firstMass6_nonneg y) (by norm_num))).trans
      ((firstMass6_upper hσ hl hp y).trans hb)
  refine ⟨fun t => 0.6 ≤ f (t : ResidueGroup q), ?_, dense_fiber hq f hmean hs hu, ?_⟩
  · intro x y hxy hy
    have h : (x : ResidueGroup q) = y := by
      apply (ZMod.intCast_eq_intCast_iff x y (3 ^ q)).mpr
      push_cast
      exact hxy
    rw [h]
    exact hy
  · intro t ht
    change 0.6 ≤ σ.firstMass6 q q ((t : ℤ) : ResidueGroup q) -
      σ.firstMass6 q (σ.dmaxF 0) ((t : ℤ) : ResidueGroup q) / 4 at ht
    rw [Int.cast_natCast, firstMass6_natCast hl le_rfl, firstMass6_natCast le_rfl hl] at ht
    exact le_sub_iff_add_le.mp ht

end Selector6

/-- A class test at precision 504135000 for the initial mass and its reserve. -/
theorem selector6 (hmix : Smooth7) :
    ∃ G : ℤ → Prop, NineRoute.Stable 504135000 G ∧
      Route.P 504135000 ≤ 2 ^ 45 * (Route.fiber 504135000 G 2).card ∧
      ∀ t : ℕ, G t → 0.6 + row6.varMass 0 (row6.dmaxF 0) t / 4 ≤
        row6.varMass 0 (row6.dmaxF 1) t := by
  have hq : row6.dmaxF 1 = 504135000 := row6_qInitial
  rw [← hq]
  have hl : row6.dmaxF 0 ≤ row6.dmaxF 1 := by
    rw [Row6.dmaxF_succ 0]
    exact Nat.le_add_right _ _
  have hp : row6.dmaxF 1 ≤ row6.dmaxF 2 := by
    rw [Row6.dmaxF_succ 1]
    exact Nat.le_add_right _ _
  refine Selector6.select (row6_engine hmix) (by rw [hq]; decide) hl ?_
    first_mean6 Row6.histogram_cost_zero
  exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hp)).trans
    (Row6.cumulative_pack 0)

end CollatzPosDens.Level.FixedTime
end
