module

public import Level.Six.Potential
public import Level.Six.Excess

/-!
# Comparing two total precisions

On a prefix with d ones, both tests have a common shift M - d.
Charge the part dominated by the reference density to the potential
at M. Only the remaining excess incurs the packing factor.
-/

@[expose] public section

namespace CollatzPosDens.Level.FixedTime.Sched

open Finset

private theorem term_comparison {a b : ℕ} (hab : a ≤ b) (η : ℝ)
    (M : ℕ) (t : ℚ) (w : BWord) (hw : ones w ≤ M) :
    |bterm (b + M - ones w) t w - bterm (a + M - ones w) t w| ≤
      η * bterm (M - ones w) t w +
      if BValid t w then (bwt w : ℝ) *
        |refExcess hab (M - ones w) η ((bsrc w t).num : ResidueGroup (b + (M - ones w)))|
      else 0 := by
  rw [Nat.add_sub_assoc hw, Nat.add_sub_assoc hw]
  by_cases hv : BValid t w
  · have hp : 0 ≤ (bwt w : ℝ) := Rat.cast_nonneg.mpr (bwt_pos _).le
    simp only [bterm, ite_eq_left hv, ← mul_sub, abs_mul, abs_of_nonneg hp]
    rw [mul_left_comm η, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ hp
    unfold refExcess
    rw [residueReduction_intCast, residueReduction_intCast]
    rw [← sub_le_iff_le_add']
    exact (le_max_left _ _).trans (le_abs_self _)
  · simp [bterm, hv]

/-- Pack a shifted band with a common upper bound on its mean excess. -/
theorem compare6 {σ : Sched} (hσ : σ.Engine6) {t : ℕ} (ht : 1 ≤ t) (j : ℕ)
    {a b : ℕ} (hab : a ≤ b) (η : ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hp : 3 ^ (b + σ.dmaxF j) * 2 ^ 40 ≤ 2 ^ σ.S j)
    (he : ∀ c : ℕ, residueAvg (b + c) (refExcess hab c η) ≤ B) :
    |σ.varMass j (b + σ.dmaxF j) t - σ.varMass j (a + σ.dmaxF j) t| ≤
      η * σ.varMass j (σ.dmaxF j) t + (3 / 4 + 2 ^ (-39 : ℤ)) * σ.W j * B := by
  let M := σ.dmaxF j
  let Q := fun d => b + (M - d)
  let f : ∀ d, ResidueGroup (Q d) → ℝ := fun d => refExcess hab (M - d) η
  have hpack := pack6 hσ ht j Q f hB (by
    intro d _ hi
    have h : Q d + d = b + M := by
      rw [show Q d = b + (M - d) from rfl, Nat.add_assoc, Nat.sub_add_cancel hi]
    rwa [h]) (by
    intro d _ _
    have hf : (fun y => |f d y|) = f d :=
      funext fun _ => abs_of_nonneg (le_max_right _ _)
    rw [hf]
    exact he (M - d))
  refine le_trans ?_ (add_le_add_right hpack _)
  unfold varMass
  rw [← sum_sub_distrib, mul_sum, ← sum_add_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun w hw => ?_)
  exact term_comparison hab η M (t : ℚ) w (mem_fam6 hσ hw).2.2.1

end CollatzPosDens.Level.FixedTime.Sched
end
