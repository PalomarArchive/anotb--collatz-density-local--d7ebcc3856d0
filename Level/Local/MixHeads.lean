module

public import Level.Local.Data
public import Level.Local.MixWindow
public import CollatzPosDens.Mixing.MxShFairBits
public import CollatzPosDens.Mixing.MxShShellWidth
public import CollatzPosDens.Mixing.MxCollisionOsc

/-!
# Summing head collisions without a conditional offset estimate

At fixed shell the heads from distinct degrees are disjoint. Their union
can therefore be counted by the offset tail on the entire fair-bit cube.
Apply Cauchy–Schwarz within each shell, then sum the shell bounds.
-/

@[expose] public section

open Finset

namespace CollatzPosDens.F7Mix

noncomputable def cost (n d j : ℕ) : ℝ :=
  ((shShellWidth j : ℝ) + 2) * ((2 : ℝ) ^ (shHeight n - 1))⁻¹ * #(shRetainedHeads n d j)

theorem cost_nonneg (n d j : ℕ) : 0 ≤ cost n d j := by
  unfold cost
  positivity

private theorem cube_bound {N j : ℕ} (U : Finset (Finset ℕ))
    (hU : ∀ β ∈ U, β ⊆ Icc 1 N ∧ (setOffset β : ℝ) ∈ mxShShell j) :
    ((shShellWidth j : ℝ) + 2) * ((2 : ℝ) ^ N)⁻¹ * #U ≤ 7 := by
  cases j with
  | zero =>
    have hsub : U ⊆ (Icc 1 N).powerset := fun β hβ => mem_powerset.2 (hU β hβ).1
    have hcnt : #U ≤ 2 ^ N := by simpa [Nat.card_Icc] using card_le_card hsub
    have hcnt' : (#U : ℝ) ≤ 2 ^ N := by exact_mod_cast hcnt
    refine (mul_le_mul_of_nonneg_left hcnt' (by positivity)).trans ?_
    rw [mul_assoc, inv_mul_cancel₀ (by positivity)]
    norm_num
  | succ j =>
    have hsub : U ⊆ {β ∈ (Icc 1 N).powerset | (2 : ℝ) ^ j ≤ (setOffset β : ℝ)} := by
      intro β hβ
      obtain ⟨hs, hj⟩ := hU β hβ
      exact mem_filter.2 ⟨mem_powerset.2 hs, le_of_mem_mxShShell_succ hj⟩
    have htail := card_setOffset_ge_le N (y := (2 : ℝ) ^ j) (by positivity)
    have hprob : (2 : ℝ)⁻¹ ^ N * #U ≤ 7 / (2 ^ j + 2) := by
      refine le_trans ?_ htail
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.2 (card_le_card hsub)) (by positivity)
    rw [shShellWidth_succ, Nat.cast_pow, Nat.cast_ofNat, mul_assoc, ← inv_pow, mul_comm]
    exact (le_div_iff₀ (by positivity)).1 hprob

/-- The weighted fair-bit mass of a shell, summed over any degrees. -/
theorem shell_cost (n j : ℕ) (S : Finset ℕ) : ∑ d ∈ S, cost n d j ≤ 7 := by
  have hdisj : (S : Set ℕ).PairwiseDisjoint (fun d => shRetainedHeads n d j) := by
    intro d _ e _ hne
    refine Finset.disjoint_left.2 (fun β hd he => hne ?_)
    exact (card_eq_of_mem_shRetainedHeads hd).symm.trans (card_eq_of_mem_shRetainedHeads he)
  unfold cost
  rw [← Finset.mul_sum, ← Nat.cast_sum, ← Finset.card_biUnion hdisj]
  apply cube_bound
  intro β hβ
  obtain ⟨d, _, hd⟩ := mem_biUnion.1 hβ
  exact ⟨subset_Icc_of_mem_shRetainedHeads hd, setOffset_mem_mxShShell_of_mem_shRetainedHeads hd⟩

private theorem root_sum_shell {n : ℕ} (hn : 2 ^ 54 ≤ n) (j : ℕ) :
    ∑ d ∈ window n, Real.sqrt (cost n d j) ≤ 2 ^ 19 * Real.sqrt (scale n) := by
  have hx : 0 ≤ scale n := zero_le_one.trans (one_le_scale hn)
  apply (pow_le_pow_iff_left₀ (sum_nonneg fun _ _ => Real.sqrt_nonneg _)
    (by positivity) two_ne_zero).1
  calc
    _ ≤ (#(window n) : ℝ) * ∑ d ∈ window n, (Real.sqrt (cost n d j)) ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    _ = (#(window n) : ℝ) * ∑ d ∈ window n, cost n d j := by
      simp_rw [Real.sq_sqrt (cost_nonneg _ _ _)]
    _ ≤ (#(window n) : ℝ) * 7 :=
      mul_le_mul_of_nonneg_left (shell_cost _ _ _) (Nat.cast_nonneg _)
    _ ≤ (2 ^ 19 * Real.sqrt (scale n)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hx]
      linarith [window_card hn]

/-- Summing the square roots of the head collision bounds costs at most
2^26 times the level in units of 2^54. -/
theorem root_sum {n : ℕ} (hn : 2 ^ 54 ≤ n) :
    ∑ x ∈ shRetainedIndex n, Real.sqrt (cost n x.1 x.2) ≤ 2 ^ 26 * scale n := by
  have hx : 0 ≤ scale n := zero_le_one.trans (one_le_scale hn)
  calc
    _ ≤ ∑ x ∈ window n ×ˢ range (shJ n + 1), Real.sqrt (cost n x.1 x.2) :=
      sum_le_sum_of_subset_of_nonneg (index_subset n) (fun _ _ _ => Real.sqrt_nonneg _)
    _ = ∑ j ∈ range (shJ n + 1), ∑ d ∈ window n, Real.sqrt (cost n d j) := by
      rw [sum_product, sum_comm]
    _ ≤ ∑ _j ∈ range (shJ n + 1), 2 ^ 19 * Real.sqrt (scale n) :=
      sum_le_sum fun j _ => root_sum_shell hn j
    _ = ((shJ n : ℝ) + 1) * (2 ^ 19 * Real.sqrt (scale n)) := by
      rw [sum_const, card_range, nsmul_eq_mul]
      push_cast
      rfl
    _ ≤ 128 * Real.sqrt (scale n) * (2 ^ 19 * Real.sqrt (scale n)) :=
      mul_le_mul_of_nonneg_right (shell_count hn) (by positivity)
    _ = 2 ^ 26 * scale n := by
      rw [mul_mul_mul_comm, Real.mul_self_sqrt hx]
      ring

end CollatzPosDens.F7Mix
end
