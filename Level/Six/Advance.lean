module

public import Level.Six.Comparison
public import Level.Six.Deletion
public import Level.Six.Scale
public import Level.Six.Reserve
public import Level.Six.LateBridge

/-!
# Propagation through the first 216 generations

At level j compare the potential with the same sum at two blocks
of extra precision, then delete the next block. The reference term
is bounded by the previous potential.
-/

@[expose] public section
namespace CollatzPosDens.Level.FixedTime.Row6

private theorem update_cost {p r z : ℝ} (hp : 0 < p) (hr : p ≤ r) (hz : 0 ≤ z) :
    0.038 / r ^ 2 * z + 600000 * p * (0.000000038 / r ^ 2) +
      600000 * p * ((1 / 2 ^ 51) / p ^ 2) ≤ 0.038 / p ^ 2 * z + 0.023 / p := by
  have hs := pow_le_pow_left₀ hp.le hr 2
  have h₁ := mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 0.038) (by positivity) hs) hz
  have h₂ := mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 0.000000038) (by positivity) hs)
      (by positivity : 0 ≤ 600000 * p)
  refine le_trans (add_le_add_left (add_le_add h₁ h₂) _) ?_
  rw [add_assoc]
  apply add_le_add le_rfl
  field_simp
  linarith only [hp]

theorem grow_level (j : ℕ) : row6.dmaxF (j + 1) ≤ row6.dmaxF (j + 2) := by
  rw [dmaxF_succ (j + 1)]
  exact Nat.le_add_right _ _

/-- One comparison of reference densities and one deletion of a binary block. -/
theorem advance (hmix : Smooth7) (hband : Band6) {v : ℕ} (hv : 1 ≤ v) (j : ℕ) :
    |row6.varMass (j + 1) (row6.dmaxF (j + 2)) v -
      row6.varMass j (row6.dmaxF (j + 1)) v| ≤
      0.038 / x j ^ 2 * row6.varMass j (row6.dmaxF j) v + 0.023 / x j := by
  let a := row6.dmaxB (j + 1)
  let b := a + row6.dmaxB (j + 2)
  have ha : 54000000 ≤ a := by
    have : (54000000 : ℝ) ≤ a := by
      change (54000000 : ℝ) ≤ row6.dmaxB (j + 1)
      linarith only [x_ge j, dmax_lower j]
    exact_mod_cast this
  have hr : x j ≤ (a : ℝ) / 54000000 := by
    change x j ≤ (row6.dmaxB (j + 1) : ℝ) / 54000000
    linarith only [dmax_lower j]
  have hx := x_pos j
  have he₁ : a + row6.dmaxF j = row6.dmaxF (j + 1) := by
    rw [dmaxF_succ j, Nat.add_comm]
  have he₂ : b + row6.dmaxF j = row6.dmaxF (j + 2) := by
    rw [dmaxF_succ (j + 1), ← he₁]
    change (a + row6.dmaxB (j + 2)) + row6.dmaxF j =
      (a + row6.dmaxF j) + row6.dmaxB (j + 2)
    ac_rfl
  have hd := Sched.delete_block6 (row6_engine hmix) hv j _ (grow_level j) (cumulative_pack j)
  have hc := Sched.compare6 (row6_engine hmix) hv j (show a ≤ b from Nat.le_add_right _ _)
    _ (by positivity : 0 ≤ 0.000000038 / ((a : ℝ) / 54000000) ^ 2)
    (by rw [he₂]; exact cumulative_pack j) (scale6 hband ha _)
  rw [he₁, he₂] at hc
  have hu := hc.trans (add_le_add_right (mul_le_mul_of_nonneg_right
    (histogram_cost_tight j) (by positivity)) _)
  have hδ := hd.2.trans ((mul_le_mul_of_nonneg_left (block_loss j) (by positivity)).trans
    (mul_le_mul_of_nonneg_right (histogram_cost_tight j) (by positivity)))
  have htri := abs_sub_le (row6.varMass (j + 1) (row6.dmaxF (j + 2)) v)
    (row6.varMass j (row6.dmaxF (j + 2)) v) (row6.varMass j (row6.dmaxF (j + 1)) v)
  rw [abs_sub_comm (row6.varMass (j + 1) _ _) (row6.varMass j (row6.dmaxF (j + 2)) v),
    abs_of_nonneg hd.1, add_comm (row6.varMass j _ _ - _)] at htri
  exact htri.trans ((add_le_add hu hδ).trans
    (update_cost hx hr (Sched.varMass_nonneg _ _ _ _)))

/-- The lower-precision test is dominated by the preceding potential. -/
theorem prior (hmix : Smooth7) {v : ℕ} (hv : 1 ≤ v) (j : ℕ) :
    row6.varMass (j + 1) (row6.dmaxF (j + 1)) v ≤
      row6.varMass j (row6.dmaxF (j + 1)) v := by
  have hp := (Nat.mul_le_mul_right (2 ^ 40) (Nat.pow_le_pow_right
    (by norm_num : 0 < 3) (grow_level j))).trans (cumulative_pack j)
  exact sub_nonneg.mp (Sched.delete_block6 (row6_engine hmix) hv j _ le_rfl hp).1

theorem propagate (hmix : Smooth7) (hband : Band6) {v : ℕ} (hv : 1 ≤ v)
    (hgood : 0.6 + row6.varMass 0 (row6.dmaxF 0) v / 4 ≤ row6.varMass 0 (row6.dmaxF 1) v) :
    row6.LatePotential6 v := by
  apply row6_latePotential hmix hv
  intro j _
  have h := positive6 (fun i => row6.varMass i (row6.dmaxF (i + 1)) v)
    (fun i => row6.varMass i (row6.dmaxF i) v)
    (Sched.varMass_nonneg _ _ _ _) hgood (prior hmix hv) (advance hmix hband hv) j
  exact le_trans (by norm_num : (0.11 : ℝ) ≤ 0.2) h

end CollatzPosDens.Level.FixedTime.Row6
end
