module

public import Level.Five.Family
public import CollatzPosDens.Mixing.MxDftReduction

/-!
# The conductor cutoff for a binary family

A transfer supported on a fixed residue of depth at least the conductor
has constant phase on its support. For smaller depths translation by the
period preserves the transfer and multiplies the phase by a nontrivial
root of unity. Hence those transfers have zero Fourier coefficient.
-/

@[expose] public section
namespace CollatzLocal.Five
open Finset CollatzPosDens CollatzPosDens.Level.FixedTime

variable {Q a B : ℕ} {ξ : ResidueGroup a} {w : BWord} {V : Finset BWord}

private theorem phase_ne_one {d : ℕ} (hd : d < a) (hξ : IsUnit ξ) :
    fxChar a (-(3 ^ d * ξ)) ≠ 1 := by
  have hn : (3 : ResidueGroup a) ^ d ≠ 0 := by
    have h : ¬ (3 : ℕ) ^ a ∣ 3 ^ d :=
      Nat.not_dvd_of_pos_of_lt (by positivity) (Nat.pow_lt_pow_right (by decide) hd)
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using mt (ZMod.natCast_eq_zero_iff _ _).mp h
  rw [← fxChar_zero a, fxChar, ZMod.injective_stdAddChar.ne_iff, neg_ne_zero]
  exact fun h => hn (hξ.mul_left_eq_zero.mp h)

/-- A transfer below the conductor is invariant under a translation
on which the character is nontrivial. -/
theorem bT_fourier_zero {k : ℕ} (haQ : a ≤ Q) (hξ : IsUnit ξ) (hw : k + ones w < a)
    (g : ResidueGroup k → ℝ) :
    ∑ y : ResidueGroup Q, (bT Q k w g y : ℂ) * fxChar a (-(residueReduction haQ y * ξ)) = 0 := by
  let D := k + ones w
  let F (y : ResidueGroup Q) := (bT Q k w g y : ℂ) * fxChar a (-(residueReduction haQ y * ξ))
  let z := fxChar a (-(3 ^ D * ξ))
  have hd : D ≤ Q := hw.le.trans haQ
  have hπ : residueReduction hd ((3 : ResidueGroup Q) ^ D) = 0 := by
    rw [map_pow, map_ofNat, three_pow_self_residueGroup]
  have hs (y : ResidueGroup Q) : F (y + 3 ^ D) = F y * z := by
    unfold F z
    rw [bT, dite_eq_left hd, map_add, hπ, add_zero, bT, dite_eq_left hd,
      map_add, map_pow, map_ofNat, add_mul, neg_add, AddChar.map_add_eq_mul, mul_assoc]
  have he : (∑ y, F y) * z = ∑ y, F y := by
    rw [sum_mul]
    exact (sum_congr rfl (fun y _ => (hs y).symm)).trans (Equiv.sum_comp (Equiv.addRight _) F)
  change ∑ y, F y = 0
  by_contra hn
  exact phase_ne_one hw hξ ((mul_eq_left₀ hn).mp he)

private theorem bT_support (haQ : a ≤ Q) (hw : ones w ≤ Q) (ha : a ≤ ones w)
    {y : ResidueGroup Q} (hy : bT Q 0 w (fun _ => 1) y ≠ 0) :
    residueReduction haQ y = dyadicRed a ⟨boff w, boff_mem_dyadic w⟩ := by
  have hd : 0 + ones w ≤ Q := by omega
  by_contra hn
  apply hy
  rw [bT, dite_eq_left hd, btransfer, sum_eq_zero, mul_zero]
  intro z hz
  exfalso
  apply hn
  have he := (mem_filter.mp hz).2
  have h0 : z.val = 0 := by have := val_lt_three_pow z; omega
  rw [bresMap, h0, Nat.cast_zero, mul_zero, zero_add (dyadicRed _ _)] at he
  have h := congrArg (residueReduction (show a ≤ 0 + ones w by omega)) he.symm
  rwa [residueReduction_residueReduction, residueReduction_dyadicRed] at h

theorem bT_fourier (haQ : a ≤ Q) (hξ : IsUnit ξ) (hw : ones w ≤ Q) :
    ((3 : ℂ) ^ Q)⁻¹ * (∑ y : ResidueGroup Q, (bT Q 0 w (fun _ => 1) y : ℂ) *
      fxChar a (-(residueReduction haQ y * ξ))) =
    if a ≤ ones w then ((2 : ℂ) ^ w.length)⁻¹ *
      fxChar a (-(dyadicRed a ⟨boff w, boff_mem_dyadic w⟩ * ξ)) else 0 := by
  split
  · next ha =>
    have h := residueAvg_bT (Q := Q) (k := 0) (v := w) (by omega) (fun _ => 1)
    rw [residueAvg_const, mul_one, residueAvg_def] at h
    have hc := congrArg Complex.ofReal h
    simp only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow,
      Complex.ofReal_ofNat, Complex.ofReal_sum] at hc
    rw [← hc, mul_assoc, sum_mul]
    refine congrArg (_ * ·) (sum_congr rfl fun y _ => ?_)
    by_cases hy : bT Q 0 w (fun _ => 1) y = 0
    · simp [hy]
    rw [bT_support haQ hw ha hy]
  · next ha =>
    rw [bT_fourier_zero haQ hξ (show 0 + ones w < a by omega), mul_zero]

/-- Only words with at least a ones contribute at conductor a. -/
theorem groupMass_cutoff (hV : V ⊆ allWords B) (hB : B ≤ Q) (haQ : a ≤ Q) (hξ : IsUnit ξ) :
    ((3 : ℂ) ^ Q)⁻¹ * (∑ y : ResidueGroup Q, (groupMass Q V y : ℂ) *
      fxChar a (-(residueReduction haQ y * ξ))) =
    ∑ w ∈ V.filter (fun w => a ≤ ones w), ((2 : ℂ) ^ B)⁻¹ *
      fxChar a (-(dyadicRed a ⟨boff w, boff_mem_dyadic w⟩ * ξ)) := by
  simp only [groupMass, Complex.ofReal_sum, sum_mul]
  rw [sum_comm, mul_sum, sum_filter]
  refine sum_congr rfl fun w hw => ?_
  have hl := mem_allWords.mp (hV hw)
  rw [bT_fourier haQ hξ (((ones_le_length w).trans_eq hl).trans hB), hl]

theorem fxChar_lift (haQ : a ≤ Q) (ξ : ResidueGroup a) (y : ResidueGroup Q) :
    fxChar Q (-(3 ^ (Q - a) * (ξ.val : ResidueGroup Q) * y)) =
      fxChar a (-(residueReduction haQ y * ξ)) := by
  obtain ⟨d, rfl⟩ : ∃ d, Q = a + d := ⟨Q - a, by omega⟩
  rw [Nat.add_sub_cancel_left, mul_assoc, ← mul_neg, fxChar_three_pow_mul,
    map_neg, map_mul, residueReduction_natCast, ZMod.natCast_zmod_val, mul_comm ξ]

/-- The same cutoff using the standard Fourier transform at the lifted frequency. -/
theorem groupMass_fxDft (hV : V ⊆ allWords B) (hB : B ≤ Q) (haQ : a ≤ Q) (hξ : IsUnit ξ) :
    ((3 : ℂ) ^ Q)⁻¹ * fxDft Q (fun y => (groupMass Q V y : ℂ))
        (3 ^ (Q - a) * (ξ.val : ResidueGroup Q)) =
    ∑ w ∈ V.filter (fun w => a ≤ ones w), ((2 : ℂ) ^ B)⁻¹ *
      fxChar a (-(dyadicRed a ⟨boff w, boff_mem_dyadic w⟩ * ξ)) := by
  simp only [fxDft, fxChar_lift haQ]
  exact groupMass_cutoff hV hB haQ hξ

end CollatzLocal.Five
end
