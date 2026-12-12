module

public import Level.Six.Potential
public import Level.Six.Row

/-!
# Returning to the terminal precision

For a prefix with d odd steps, the variable potential tests the source
at level L - d. The fixed potential always tests it at the schedule
level. Packing the difference by count lets us use the same quadratic
mixing bound on each class.
-/

@[expose] public section

open Finset

namespace CollatzPosDens.Level.FixedTime

/-- At a sufficiently large total precision, the loss in returning to
the terminal level is bounded by one mixing error per count class. -/
theorem Sched.varMass_sub_Z_le6 {σ : Sched} (hσ : σ.Engine6) {t : ℕ} (ht : 1 ≤ t)
    {j : ℕ} (hj : 216 ≤ j) {L : ℕ} (hL : σ.k j + σ.dmaxF j ≤ L)
    (hp : 3 ^ L * 2 ^ 40 ≤ 2 ^ σ.S j) :
    |σ.varMass j L t - σ.Z j t| ≤ (3 / 4 + 2 ^ (-39 : ℤ)) * σ.W j * mix7 (σ.k j) := by
  -- Truncate the count outside the window so the projection is defined everywhere.
  let Q (d : ℕ) := L - min d (σ.dmaxF j)
  have hk (d : ℕ) : σ.k j ≤ Q d := by
    unfold Q
    omega
  let f : ∀ d, ResidueGroup (Q d) → ℝ := fun d y =>
    refDensity (Q d) y - refDensity (σ.k j) (residueReduction (hk d) y)
  have hQ (d : ℕ) (hd : d ≤ σ.dmaxF j) : L - d = Q d := by
    unfold Q
    rw [min_eq_left hd]
  have hpk : ∀ d, σ.dminF j ≤ d → d ≤ σ.dmaxF j →
      3 ^ (Q d + d) * 2 ^ 40 ≤ 2 ^ σ.S j := by
    intro d _ hd
    rwa [← hQ d hd, Nat.sub_add_cancel (by omega : d ≤ L)]
  have havg : ∀ d, σ.dminF j ≤ d → d ≤ σ.dmaxF j →
      residueAvg (Q d) (fun y => |f d y|) ≤ mix7 (σ.k j) :=
    fun d _ _ => hσ.smooth (hσ.gate j hj) (hk d)
  have hm : 0 ≤ mix7 (σ.k j) := by unfold mix7; positivity
  refine le_trans ?_ (Sched.pack6 hσ ht j Q f hm hpk havg)
  rw [Sched.varMass, Sched.Z, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro w hw
  obtain ⟨-, -, hd, -⟩ := Sched.mem_fam6 hσ hw
  rw [hQ _ hd]
  by_cases hv : BValid (t : ℚ) w
  · have hw₀ : 0 < (bwt w : ℝ) := by exact_mod_cast bwt_pos w
    simp only [Sched.bterm, ite_eq_left hv, ← mul_sub, abs_mul, abs_of_pos hw₀,
      f, residueReduction_intCast, le_refl]
  · simp [Sched.bterm, hv]

/-- One generation of extra precision fits the two-block packing bound. -/
theorem row6_bridge (hmix : Smooth7) {t : ℕ} (ht : 1 ≤ t) {j : ℕ} (hj : 216 ≤ j) :
    |row6.varMass j (row6.dmaxF (j + 1)) t - row6.Z j t| ≤ 0.000032 := by
  have hL : row6.k j + row6.dmaxF j ≤ row6.dmaxF (j + 1) := by
    rw [Row6.dmaxF_succ, Row6.k_eq, Nat.add_comm (row6.dminB (j + 1))]
    exact add_le_add le_rfl (Row6.dminB_le_dmaxB (j + 1))
  have hstep : row6.dmaxF (j + 1) ≤ row6.dmaxF (j + 2) := by
    rw [Row6.dmaxF_succ (j + 1)]
    exact Nat.le_add_right _ _
  have hp : 3 ^ row6.dmaxF (j + 1) * 2 ^ 40 ≤ 2 ^ row6.S j :=
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hstep)).trans
      (Row6.cumulative_pack j)
  exact (Sched.varMass_sub_Z_le6 (row6_engine hmix) ht hj hL hp).trans
    (Row6.mix_cost_late j hj).le

theorem row6_latePotential (hmix : Smooth7) {t : ℕ} (ht : 1 ≤ t)
    (hvar : ∀ j, 216 ≤ j → (0.11 : ℝ) ≤ row6.varMass j (row6.dmaxF (j + 1)) t) :
    row6.LatePotential6 t := by
  intro j hj
  have h := (le_abs_self _).trans (row6_bridge hmix ht hj)
  linarith only [h, hvar j hj]

end CollatzPosDens.Level.FixedTime

end
