/-
Adapted from CollatzPosDens.Mixing, Copyright (c) 2026 Axiom Math.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Level.Six.BandMass
public import CollatzPosDens.Mixing.MxTailDecay

/-!
# Fourier estimate on the unmarked continuation

The lower bound for the primitive conductor is 17/108 of the lower
endpoint. This exceeds 2^23 in every band at the chosen gate.
-/

@[expose] public section

open Finset

namespace CollatzPosDens.Band6

/-- Decay for primitive frequencies, squared to use integer powers. -/
def FourierBound : Prop :=
  ∀ (s : ℕ), 2 ^ 23 ≤ s → ∀ y : ResidueGroup s, IsResidueUnit y →
      ‖refLawDft s y‖ ^ 2 * (s : ℝ) ^ 5 ≤ (2048 : ℝ) ^ 5

noncomputable def spectralCost (m : ℕ) : ℝ :=
  (2048 : ℝ) ^ 5 / (8500000 * ((m : ℝ) / 54000000)) ^ 5

theorem spectralCost_nonneg (m : ℕ) : 0 ≤ spectralCost m := by
  unfold spectralCost
  positivity

private theorem reduced (hF : FourierBound) {m T a : ℕ} (hm : 54000000 ≤ m)
    (haT : a ≤ T) (hsize : 17 * m ≤ 108 * (T + 1 - a)) (ω : ResidueGroup T)
    (hω : ¬ 3 ^ a ∣ ω.val) : ‖refLawDft T ω‖ ^ 2 ≤ spectralCost m := by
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
  have hgate : 2 ^ 23 ≤ r := by omega
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hr : 17 * (m : ℝ) ≤ 108 * (r : ℝ) := by
    exact_mod_cast (show 17 * m ≤ 108 * r by omega)
  have hr' : 8500000 * ((m : ℝ) / 54000000) ≤ (r : ℝ) := by linarith
  rw [spectralCost, le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hr' 5)
    (sq_nonneg _)).trans (hF r hgate _ hunit)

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

private theorem tail_bound (hF : FourierBound) {n k l m : ℕ}
    (hm : 54000000 ≤ m) (hmn : m ≤ n) (hkm : k < m)
    (hsize : 17 * m ≤ 108 * (m - k)) {ξ : ResidueGroup n}
    (hξ : (3 : ResidueGroup n) ^ m * ξ ≠ 0) :
    ‖fxDft n (fun x => ((tailLaw n k l x).toReal : ℂ)) ξ‖ ^ 2 ≤ spectralCost m := by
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
  exact reduced hF hm ha (by omega) _ hnd

theorem tail_fourier (hF : FourierBound) {a b d : ℕ} (ha : 54000000 ≤ a)
    (hab : a ≤ b) (hr : 100 * b ≤ 106 * a) (hd : d ∈ degrees b)
    {ξ : ResidueGroup b} (hξ : (3 : ResidueGroup b) ^ a * ξ ≠ 0) :
    ‖fxDft b (fun x => (tailMass b d x : ℂ)) ξ‖ ^ 2 ≤ spectralCost a := by
  obtain ⟨-, -, hdb⟩ := degree_bounds (ha.trans hab) hd
  exact tail_bound hF (k := d - 1) (l := depth b) ha hab (by omega) (by omega) hξ

end CollatzPosDens.Band6
end
