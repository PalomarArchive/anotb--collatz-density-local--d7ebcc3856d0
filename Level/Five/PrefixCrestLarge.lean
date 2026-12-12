module

public import Level.Five.PrefixCrest
public import Level.Five.PrefixWeightPeak
public import Level.Five.LargePriceDefs

/-!
# Three comparison weights on one block

The maximum of the three exponential prices controls the retained
counts. The count norm adds their squares. The discarded counts use
the raw binomial mass at the full length.
-/

@[expose] public section
namespace CollatzLocal.Five.Large
open Finset CollatzPosDens Marked Weight

theorem dft_le_cost {s u k M : ℕ} (hn : k + M = u + 15) (hM : 63 ≤ M) (hm : M < 8192)
    {x : ResidueGroup s} {a : ℤ} (hx : x = 2 ^ u * (a : ResidueGroup s))
    (ha : Odd a) (hb : 2 ^ (u + 1) * |a| ≤ (3 : ℤ) ^ s)
    {f : ℕ → ℂ} (hf : Bounded f) {P : ℝ} (hP : 0 ≤ P)
    (hreg : ∀ j, 4 ≤ s - j → P * price s (k + M) j x f ≤ envelope (Medium.s₀ u) j) :
    P * ‖dft s x f‖ ≤ cost u k M s P := by
  let y : ℝ := Medium.s₀ u
  let I : Finset ℕ := {0, 1, 2}
  let A (i : ℕ) := if i = 0 then aT y else if i = 1 then aB y else 1
  let Z (i : ℕ) := if i = 0 then Swap.t else if i = 1 then b else c
  have hI : I.Nonempty := ⟨0, by simp [I]⟩
  have hA (i : ℕ) (_hi : i ∈ I) : 0 ≤ A i := by
    unfold A
    split_ifs
    · exact (aT_pos _).le
    · exact (aB_pos _).le
    · exact zero_le_one
  have hZ (i : ℕ) (_hi : i ∈ I) : 1 ≤ Z i := by
    unfold Z
    split_ifs
    · exact t_gt_one.le
    · exact b_gt_one.le
    · exact c_gt_one.le
  have ht (i : ℕ) (_hi : i ∈ I) : Z i ≤ 41 / 40 := by
    unfold Z
    split_ifs
    · exact le_rfl
    · exact b_lt_t.le
    · exact (c_lt_b.trans b_lt_t).le
  let T : Set ℕ := {j | j + 3 < s}
  let off (j : ℕ) : ℝ := P * (if s ≤ j + 3 then 1 else 0)
  have hT (j : ℕ) (_hj : j ≤ k + M) (hjT : j ∈ T) : j < s := by
    change j + 3 < s at hjT
    omega
  have hoff (j : ℕ) (_hj : j ≤ k + M) : 0 ≤ off j := by unfold off; split <;> positivity
  have hbad (j : ℕ) (_hj : j ≤ k + M) (hjT : j ∉ T) :
      P * price s (k + M) j x f ≤ off j := by
    change ¬j + 3 < s at hjT
    unfold off
    rw [ite_eq_left (le_of_not_gt hjT)]
    exact mul_le_mul_of_nonneg_left (hf.price_le_one ..) hP
  have hgood (j : ℕ) (_hj : j ≤ k + M) (hjT : j ∈ T) :
      P * price s (k + M) j x f ≤ I.sup' hI (fun i => A i * Z i ^ j) := by
    change j + 3 < s at hjT
    refine (hreg j (by omega)).trans ?_
    rw [envelope]
    refine max_le ((le_sup'_iff hI).mpr ⟨0, by simp [I], le_rfl⟩) (max_le
      ((le_sup'_iff hI).mpr ⟨1, by simp [I], le_rfl⟩) ?_)
    exact (le_sup'_iff hI).mpr ⟨2, by simp [I], by simp [A, Z]⟩
  refine (block_bound (r := 14) hn hM (by decide) hm (by omega) hx ha hb hf hP
    hT off hoff hbad hI A Z hA hZ ht hgood).trans_eq ?_
  have hsum (F : ℕ → ℝ) : ∑ i ∈ I, F i = F 0 + (F 1 + F 2) := by simp [I]
  unfold off
  rw [hsum, hsum, avg_mul]
  simp [A, Z, y, cost, avg, Medium.high]

theorem peak_le_cost {s u k M : ℕ} {x : ResidueGroup s} {f : ℕ → ℂ} (hp : Peak Weight.P s x f)
    (hn : k + M = u + 15) (hM : 63 ≤ M) (hm : M < 8192) (hl : 550 ≤ u)
    (hy : 200 * (u + 1) < 317 * s) {a : ℤ} (hx : x = 2 ^ u * (a : ResidueGroup s))
    (ha : Odd a) (hb : 2 ^ (u + 1) * |a| ≤ (3 : ℤ) ^ s) :
    1 ≤ cost u k M s (Weight.P s / (Weight.P s * ‖dft s x f‖)) := by
  have h₀ : (205 : ℝ) ≤ Medium.s₀ u := by
    exact_mod_cast (show 205 ≤ Medium.s₀ u by unfold Medium.s₀; omega)
  have hs : (Medium.s₀ u : ℝ) ≤ s := by
    exact_mod_cast (show Medium.s₀ u ≤ s by unfold Medium.s₀; omega)
  exact hp.normalized.symm.le.trans (dft_le_cost hn hM hm hx ha hb hp.bounded
    (hp.slope comparison).nonneg (fun _ hd => peak_long hp h₀ hs _ hd))

end CollatzLocal.Five.Large
end
