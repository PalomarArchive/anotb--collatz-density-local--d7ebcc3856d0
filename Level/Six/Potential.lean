module

public import Level.Six.Terminal

/-!
# Residue tests with a precision that depends on the odd count

Fix the total ternary precision before reading a prefix. A prefix with
d ones uses d of those digits. The rest are available to evaluate the
density at its source. Within each fixed-count class this is an ordinary
test on a single residue group.
-/

@[expose] public section
namespace CollatzPosDens.Level.FixedTime.Sched

open Finset

variable {σ : Sched}

/-- Reference mass at total precision L, with one digit consumed per odd step. -/
noncomputable def varMass (σ : Sched) (j L t : ℕ) : ℝ :=
  ∑ w ∈ σ.fam j, bterm (L - ones w) (t : ℚ) w

theorem varMass_nonneg (σ : Sched) (j L t : ℕ) : 0 ≤ σ.varMass j L t := by
  refine sum_nonneg fun w _ => ?_
  unfold bterm
  split
  · exact mul_nonneg (Rat.cast_nonneg.mpr (bwt_pos _).le) (refDensity_nonneg _ _)
  · exact le_rfl

/-- Packing for arbitrary tests, one for each possible prefix count. -/
theorem pack6 (hσ : σ.Engine6) {t : ℕ} (ht : 1 ≤ t) (j : ℕ)
    (Q : ℕ → ℕ) (f : ∀ d, ResidueGroup (Q d) → ℝ)
    {B : ℝ} (hb : 0 ≤ B)
    (hp : ∀ d, σ.dminF j ≤ d → d ≤ σ.dmaxF j →
      3 ^ (Q d + d) * 2 ^ 40 ≤ 2 ^ σ.S j)
    (havg : ∀ d, σ.dminF j ≤ d → d ≤ σ.dmaxF j →
      residueAvg (Q d) (fun y => |f d y|) ≤ B) :
    ∑ w ∈ σ.fam j, (if BValid (t : ℚ) w then
        (bwt w : ℝ) * |f (ones w) ((bsrc w t).num : ResidueGroup (Q (ones w)))| else 0) ≤
      (3 / 4 + 2 ^ (-39 : ℤ)) * σ.W j * B := by
  rw [← sum_fiberwise_of_maps_to (s := σ.fam j) (t := Icc (σ.dminF j) (σ.dmaxF j))
    (g := ones) (fun w hw => by
      obtain ⟨-, h₁, h₂, -⟩ := mem_fam6 hσ hw
      exact mem_Icc.2 ⟨h₁, h₂⟩)]
  calc
    _ ≤ ∑ _d ∈ Icc (σ.dminF j) (σ.dmaxF j), (3 / 4 + 2 ^ (-39 : ℤ)) * B := by
      refine sum_le_sum fun d hd => ?_
      obtain ⟨lo, hi⟩ := mem_Icc.1 hd
      have hcls := class_sum_le (Q := Q d) (S := σ.S j) (d := d) ht
        (A' := 3 / 4 + 2 ^ (-100 : ℤ)) (by positivity) ((σ.fam j).filter (fun w => ones w = d))
        (fun w hw => by
          obtain ⟨hw₁, hw₂⟩ := mem_filter.1 hw
          obtain ⟨hl, -, -, ho⟩ := mem_fam6 hσ hw₁
          exact ⟨hl, hw₂, ho⟩) (f d)
      refine le_trans ?_ (hcls.trans ?_)
      · exact le_of_eq (sum_congr rfl fun w hw => by rw [(mem_filter.1 hw).2])
      have hs : (3 : ℝ) ^ (Q d + d) * 2 ^ 40 ≤ 2 ^ σ.S j := by
        exact_mod_cast hp d lo hi
      have hq : (3 : ℝ) ^ (Q d + d) / 2 ^ σ.S j ≤ 1 / 2 ^ 40 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
        exact hs
      have ha : (3 / 4 + 2 ^ (-100 : ℤ) : ℝ) + 3 ^ (Q d + d) / 2 ^ σ.S j ≤
          3 / 4 + 2 ^ (-39 : ℤ) := by
        refine le_trans (add_le_add_right hq _) ?_
        norm_num
      exact (mul_le_mul_of_nonneg_left (havg d lo hi) (by positivity)).trans
        (mul_le_mul_of_nonneg_right ha hb)
    _ ≤ _ := by
      have hsize : ((Icc (σ.dminF j) (σ.dmaxF j)).card : ℝ) ≤ σ.W j := by
        exact_mod_cast (show (Icc (σ.dminF j) (σ.dmaxF j)).card ≤ σ.W j by
          rw [Nat.card_Icc]
          unfold W
          omega)
      rw [sum_const, nsmul_eq_mul, mul_comm (3 / 4 + 2 ^ (-39 : ℤ) : ℝ) (σ.W j : ℝ), mul_assoc]
      exact mul_le_mul_of_nonneg_right hsize (by positivity)

end CollatzPosDens.Level.FixedTime.Sched
end
