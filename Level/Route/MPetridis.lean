module

public import Level.Route.MDefs

/-!
# Small growth in the original group bounds all the binary neighborhoods

We need the same minimizing set for every number of translates. This is the
Petridis step in Mathlib's proof of the Plünnecke--Ruzsa inequality, used
here before passing to a difference set.
-/

@[expose] public section
namespace Route.Moment
open Finset Real
open scoped Pointwise

section
variable {G : Type} [AddCommGroup G] [DecidableEq G]

private theorem iterate_min {A T : Finset G} (ha : A.Nonempty)
    (hmin : ∀ Y ⊆ A, (A + T).card * Y.card ≤ (Y + T).card * A.card) (k : ℕ) :
    ((A + k • T).card : ℝ) ≤ ((A + T).card / (A.card : ℝ)) ^ k * A.card := by
  have hc : 0 < (A.card : ℝ) := by exact_mod_cast ha.card_pos
  induction k with
  | zero => simp
  | succ k ih =>
    apply le_of_mul_le_mul_right _ hc
    calc
      ((A + (k + 1) • T).card : ℝ) * A.card =
          (k • T + A + T).card * (A.card : ℝ) := by
            rw [succ_nsmul, add_left_comm, add_assoc]
      _ ≤ (A+T).card * ((k • T + A).card : ℝ) := by
        exact_mod_cast pluennecke_petridis_inequality_add (k • T) hmin
      _ ≤ (A+T).card * (((A+T).card / (A.card : ℝ))^k * A.card) := by
        rw [add_comm (k • T) A]
        exact mul_le_mul_of_nonneg_left ih (by positivity)
      _ = _ := by rw [pow_succ]; field_simp

theorem minimize {A T : Finset G} (ha : A.Nonempty) :
    ∃ X ⊆ A, X.Nonempty ∧
      ((X + T).card / (X.card : ℝ) ≤ (A + T).card / (A.card : ℝ)) ∧
      ∀ k : ℕ, ((X + k • T).card : ℝ) ≤ ((X + T).card / (X.card : ℝ)) ^ k * X.card := by
  have ha' : A ∈ A.powerset.erase ∅ := mem_erase_of_ne_of_mem ha.ne_empty (mem_powerset_self _)
  obtain ⟨X, hX, hmin⟩ := exists_min_image (A.powerset.erase ∅)
    (fun Z => (Z + T).card / (Z.card : ℝ)) ⟨A, ha'⟩
  rw [mem_erase, mem_powerset, ← nonempty_iff_ne_empty] at hX
  refine ⟨X, hX.2, hX.1, hmin A ha', iterate_min hX.1 ?_⟩
  intro Y hY
  obtain rfl | hy := Y.eq_empty_or_nonempty
  · simp
  have hxpos : 0 < (X.card : ℝ) := by exact_mod_cast hX.1.card_pos
  have hypos : 0 < (Y.card : ℝ) := by exact_mod_cast hy.card_pos
  have hm := hmin Y (mem_erase_of_ne_of_mem hy.ne_empty (mem_powerset.mpr (hY.trans hX.2)))
  exact_mod_cast (div_le_div_iff₀ hxpos hypos).mp hm

end

private theorem translate_aux {n r : ℕ} {A S : Finset (ZMod (P n))}
    (hr : ∃ b : ZMod (P n), ∀ x y : ℕ,
      x < 2^bits n → y < 2^bits n → Hit (bits n) r x y →
        pt n y - pt n x + b ∈ S) :
    ∃ B : Finset (ZMod (P n)), B.card = (A + S).card ∧
      dest (bits n) (lifts n A) r ⊆ lifts n B := by
  classical
  obtain ⟨b,hb⟩ := hr
  refine ⟨(A + S) + {-b}, card_add_singleton _ _, ?_⟩
  intro y hy
  rw [dest, mem_filter, mem_range] at hy
  obtain ⟨ylt,x,hx,hit⟩ := hy
  rw [lifts, mem_filter, mem_range] at hx ⊢
  refine ⟨ylt, ?_⟩
  have he := hb x y hx.1 ylt hit
  have hs := Finset.add_mem_add (Finset.add_mem_add hx.2 he) (mem_singleton_self (-b))
  rw [← add_assoc, add_sub_cancel, add_neg_cancel_right] at hs
  exact hs

/-- Comparing volumes before and after lifting a minimizing set to binary words. -/
theorem growth_of_min (hl : LiftBounds) (hcost : CostBound)
    {n : ℕ} (hn : Window n) {T X : Finset (ZMod (P n))}
    (hr : Realizes n T) (hx : X.Nonempty) (hd : 1 / 2 ≤ loss n X.card)
    (hh : ∀ k : ℕ, ((X + k • T).card : ℝ) ≤ ((X + T).card / (X.card : ℝ)) ^ k * X.card) :
    let g := log ((X + T).card / (X.card : ℝ))
    88 * sqrt (loss n X.card) / sqrt n ≤ g ∨ loss n X.card / 2^105 ≤ g := by
  let g := log ((X + T).card / (X.card : ℝ))
  have hpc : (0:ℝ) < P n := by unfold P; positivity
  have hxc : (0:ℝ) < X.card := by exact_mod_cast hx.card_pos
  have hr1 : 1 ≤ (X+T).card / (X.card : ℝ) := by
    apply (one_le_div hxc).2
    exact_mod_cast (card_le_card_add_right hr.1 : X.card ≤ (X + T).card)
  have hg : 0 ≤ g := log_nonneg hr1
  have hexp : exp (-(loss n X.card)) = X.card / (P n : ℝ) := by
    rw [loss, exp_neg, exp_log (by positivity), inv_div]
  apply hcost n hn (lifts n X) (filter_subset _ _) (loss n X.card) g hd hg
  · rw [hexp]
    exact (hl n hn X).1
  intro r hrt
  obtain ⟨B,hb,hB⟩ := translate_aux (A := X) (S := pay r • T) (hr.2 r hrt)
  have hvol : volume (bits n) (dest (bits n) (lifts n X) r) ≤ volume (bits n) (lifts n B) :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card hB)) (by positivity)
  have hpay : (pay r : ℝ) ≤ 2 * (extra : ℝ) + 1 + (r : ℝ) / 60 := by
    have he : pay r * 60 ≤ (2 * extra + 1) * 60 + r := by
      unfold pay numRows; omega
    have he' : (pay r : ℝ) * 60 ≤ (2 * (extra : ℝ) + 1) * 60 + r := by exact_mod_cast he
    linarith only [he']
  have hcard : (B.card : ℝ) ≤ exp (g * (2 * (extra : ℝ) + 1) + g * (r:ℝ) / 60) * X.card := by
    rw [hb]
    refine (hh (pay r)).trans (mul_le_mul_of_nonneg_right ?_ hxc.le)
    rw [← exp_log (lt_of_lt_of_le zero_lt_one hr1), ← exp_nat_mul, Real.exp_le_exp]
    change (pay r : ℝ) * g ≤ _
    linarith only [mul_le_mul_of_nonneg_left hpay hg]
  apply hvol.trans
  apply (hl n hn B).2.trans
  rw [hexp]
  calc
    _ ≤ 1001 / 1000 * (exp (g * (2 * (extra : ℝ) + 1) + g * (r:ℝ) / 60) * X.card / P n) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hcard hpc.le) (by norm_num)
    _ = _ := by rw [exp_add]; ring

end Route.Moment
