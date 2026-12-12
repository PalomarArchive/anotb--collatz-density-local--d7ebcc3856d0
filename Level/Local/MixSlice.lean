/-
Parts adapted from CollatzPosDens.Mixing, Copyright (c) 2026 Axiom Math.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Level.Local.Data
public import Level.Local.MixHeads
public import CollatzPosDens.Mixing.MxShGateOsc
public import CollatzPosDens.Mixing.MxShSlicesDisjoint
public import CollatzPosDens.Mixing.MxOscSubadditive
public import CollatzPosDens.Mixing.MxSubmassLe
public import CollatzPosDens.Mixing.MxSubmassUnion

/-!
# Cubic decay on each retained slice

The reduction of MxTailDecay gives a primitive coefficient at level
at least 2n/15. At the reduced gate this is already above 2^51.
Apply the convolution and collision estimates of MxShGateOsc, then
sum all slices via the unconditional head estimate.
-/

@[expose] public section

open scoped ENNReal
open Finset

namespace CollatzPosDens.F7Mix

noncomputable def delta (n : ℕ) : ℝ := (2 : ℝ) ^ 84 / (2 * (n : ℝ) / 15) ^ 3

theorem delta_nonneg (n : ℕ) : 0 ≤ delta n := by
  unfold delta
  positivity

private theorem reduced (hF : Cubic7) {n T a : ℕ} (hn : 2 ^ 54 ≤ n)
    (haT : a ≤ T) (h15 : 2 * n ≤ 15 * (T + 1 - a)) (ω : ResidueGroup T)
    (hω : ¬ 3 ^ a ∣ ω.val) : ‖refLawDft T ω‖ ≤ delta n := by
  have hω0 : ω.val ≠ 0 := fun h => hω (h ▸ dvd_zero _)
  obtain ⟨j, hj1, hj2⟩ : ∃ j, 3 ^ j ∣ ω.val ∧ ¬ 3 ^ (j + 1) ∣ ω.val :=
    ⟨padicValNat 3 ω.val, pow_padicValNat_dvd, pow_succ_padicValNat_not_dvd hω0⟩
  have hja : j < a := not_le.1 fun h => hω ((pow_dvd_pow 3 h).trans hj1)
  obtain ⟨η₀, hη₀⟩ := hj1
  have h3η : ¬ 3 ∣ η₀ := by
    rintro ⟨t, rfl⟩
    exact hj2 ⟨t, by rw [hη₀, pow_succ]; ring⟩
  obtain ⟨r, rfl⟩ : ∃ r, T = r + j := ⟨T - j, by omega⟩
  have hωη : ω = 3 ^ j * (η₀ : ResidueGroup (r + j)) := by
    rw [← ZMod.natCast_zmod_val ω, hη₀]
    push_cast
    rfl
  have hunit : IsResidueUnit (η₀ : ResidueGroup r) := by
    rw [IsResidueUnit, ZMod.val_natCast]
    exact fun h => h3η ((Nat.dvd_mod_iff (dvd_pow_self 3 (by omega))).1 h)
  rw [hωη, refLawDft_three_pow_mul, residueReduction_natCast]
  have hr : 2 ^ 51 ≤ r := by omega
  refine (hF r hr _ hunit).trans ?_
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hr' : (2 : ℝ) * n / 15 ≤ r := by
    rw [div_le_iff₀ (by norm_num)]
    exact_mod_cast (show 2 * n ≤ r * 15 by omega)
  unfold delta
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_left₀ (by positivity) hr' _)

/-- In `G_n`, if the reduction of `ξ` modulo `3^{n-m}` vanishes then `3^m ξ = 0`. -/
private theorem annihilation {n m : ℕ} (hmn : m ≤ n) (ξ : ResidueGroup n)
    (hξ : residueReduction (Nat.sub_le n m) ξ = 0) : (3 : ResidueGroup n) ^ m * ξ = 0 := by
  obtain ⟨t, ht⟩ := (residueReduction_eq_zero_iff _ ξ).1 hξ
  rw [← ZMod.natCast_zmod_val ξ, ht]
  have h : (3 : ResidueGroup n) ^ m * ((3 ^ (n - m) * t : ℕ) : ResidueGroup n) =
      ((3 ^ n : ℕ) : ResidueGroup n) * t := by
    push_cast
    rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hmn]
  rw [h, ZMod.natCast_self, zero_mul]

theorem tail_decay (hF : Cubic7) {n k l m : ℕ} (hn : 2 ^ 54 ≤ n) (hmn : m ≤ n)
    (hkm : k < m) (h15 : 2 * n ≤ 15 * (m - k)) {ξ : ResidueGroup n}
    (hξ : (3 : ResidueGroup n) ^ m * ξ ≠ 0) :
    ‖fxDft n (fun x => ((tailLaw n k l x).toReal : ℂ)) ξ‖ ≤ delta n := by
  obtain ⟨T, rfl⟩ : ∃ T, n = T + (k + 1) := ⟨n - (k + 1), by omega⟩
  rw [fxDft_tailLaw_eq_refLawDft]
  have ha : T + (k + 1) - m ≤ T := by omega
  have hnd : ¬ 3 ^ (T + (k + 1) - m) ∣
      (residueReduction (Nat.le_add_right T (k + 1)) (2⁻¹ ^ l * ξ)).val := by
    intro hd
    apply hξ
    apply annihilation hmn
    have h0 : residueReduction ha
        (residueReduction (Nat.le_add_right T (k + 1)) (2⁻¹ ^ l * ξ)) = 0 :=
      (residueReduction_eq_zero_iff ha _).2 hd
    rw [residueReduction_residueReduction, map_mul] at h0
    have h2 := congrArg (residueReduction (Nat.sub_le (T + (k + 1)) m))
      (two_pow_mul_inv_two_pow (T + (k + 1)) l)
    rw [map_mul, map_one] at h2
    linear_combination (residueReduction (Nat.sub_le (T + (k + 1)) m) (2 ^ l)) * h0 -
      (residueReduction (Nat.sub_le (T + (k + 1)) m) ξ) * h2
  exact reduced hF hn ha (by omega) _ hnd

theorem slice (hF : Cubic7) {n m d : ℕ} (hn : 2 ^ 54 ≤ n) (hmn : m ≤ n)
    (h25 : 25 * n ≤ 27 * m) (hd1 : 1 ≤ d) (hdhi : (d : ℤ) ≤ shKHi n - 1) (j : ℕ) :
    oscillation hmn (fun y => (subMass n (mxShSlice n d j) y).toReal) ≤
      delta n * Real.sqrt (cost n d j) := by
  set N := shHeight n - 1
  have hwin := high hn
  have hdZ : 21600 * (d : ℤ) < 17119 * (n : ℤ) + 10800 := by linarith
  have hdm : d - 1 < m := by omega
  have hdn : d < n := by omega
  have h15 : 2 * n ≤ 15 * (m - (d - 1)) := by omega
  have hn1 : 1 ≤ n := by omega
  set H : ResidueGroup n → ℝ := fun y => (shHeadMeasure n d j y : ℝ)
  set T : ResidueGroup n → ℝ := fun x => (tailLaw n (d - 1) N x).toReal
  set δ : ℝ := delta n
  have hconv : ∀ x, (subMass n (mxShSlice n d j) x).toReal = ∑ y, H y * T (x - y) := by
    intro x
    rw [subMass_mxShSlice_eq_sum hd1 hdn j x, ENNReal.toReal_sum]
    · refine sum_congr rfl fun y _ => ?_
      rw [ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by exact_mod_cast shHeadMeasure_nonneg n d j y)]
    · exact fun y _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (tailLaw_ne_top _ _ _ _)
  have hδ0 : 0 ≤ δ := delta_nonneg n
  have hosc := oscillation_sq_le_of_convolution hmn H T _ hconv δ
    (fun ξ hξ => tail_decay hF (l := N) hn hmn hdm h15 hξ)
  have hsqR : (3 : ℝ) ^ n * ∑ y, H y ^ 2 ≤
      ((shShellWidth j : ℝ) + 2) * ((2 : ℝ) ^ N)⁻¹ * #(shRetainedHeads n d j) := by
    have := pow_three_mul_sum_shHeadMeasure_sq_le hn1 d j
    have h' := (Rat.cast_le (K := ℝ)).2 this
    push_cast at h'
    simpa [H] using h'
  have hrhs : 0 ≤ δ * Real.sqrt (((shShellWidth j : ℝ) + 2) * ((2 : ℝ) ^ N)⁻¹ *
      #(shRetainedHeads n d j)) :=
    mul_nonneg hδ0 (Real.sqrt_nonneg _)
  have hsq : oscillation hmn (fun y => (subMass n (mxShSlice n d j) y).toReal) ^ 2 ≤
      (δ * Real.sqrt (((shShellWidth j : ℝ) + 2) * ((2 : ℝ) ^ N)⁻¹ *
        #(shRetainedHeads n d j))) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    calc _ ≤ δ ^ 2 * 3 ^ n * ∑ y, H y ^ 2 := hosc
      _ = δ ^ 2 * ((3 : ℝ) ^ n * ∑ y, H y ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsqR (sq_nonneg δ)
  exact (pow_le_pow_iff_left₀ (oscillation_nonneg _ _) hrhs two_ne_zero).1 hsq

theorem retained (hF : Cubic7) {n m : ℕ} (hn : 2 ^ 54 ≤ n) (hmn : m ≤ n)
    (h25 : 25 * n ≤ 27 * m) :
    oscillation hmn (fun y => (subMass n (shRetained n) y).toReal) ≤
      delta n * (2 ^ 26 * scale n) := by
  set I := shRetainedIndex n with hI
  set V : ℕ × ℕ → Set Word := fun x => mxShSlice n x.1 x.2 with hV
  have hdisj : (I : Set (ℕ × ℕ)).PairwiseDisjoint V := by
    intro x _ y _ hxy
    rw [Function.onFun, Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty]
    exact fun h => hxy (eq_of_mxShSlice_shRetainedHeads_inter_nonempty h)
  have hlen : ∀ x, V x ⊆ {w : Word | w.length = n} := fun x _ hw => length_of_mem_mxShSlice hw
  have hsum : (fun y => (subMass n (shRetained n) y).toReal) =
      ∑ x ∈ I, fun y => (subMass n (V x) y).toReal := by
    funext y
    rw [Finset.sum_apply, shRetained_eq_biUnion_shRetainedIndex, subMass_biUnion_finset n I hdisj,
      ENNReal.toReal_sum fun x _ => subMass_ne_top_of_subset_length n (hlen x) y]
  have hterm : ∀ x ∈ I, oscillation hmn (fun y => (subMass n (V x) y).toReal) ≤
      delta n * Real.sqrt (cost n x.1 x.2) := by
    rintro ⟨d, j⟩ hx
    obtain ⟨-, hklo, hkhi, -⟩ := mem_shRetainedIndex.1 hx
    have hd1 : 1 ≤ d := by have := low hn; omega
    exact slice hF hn hmn h25 hd1 hkhi j
  rw [hsum]
  calc
    _ ≤ ∑ x ∈ I, oscillation hmn (fun y => (subMass n (V x) y).toReal) :=
      oscillation_sum_le hmn I _
    _ ≤ ∑ x ∈ I, delta n * Real.sqrt (cost n x.1 x.2) := sum_le_sum hterm
    _ = delta n * ∑ x ∈ I, Real.sqrt (cost n x.1 x.2) := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (root_sum hn) (delta_nonneg n)

end CollatzPosDens.F7Mix
end
