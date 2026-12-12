module

public import Level.Dyadic.Group
public import CollatzPosDens.Mixing.MxDftReduction

/-!
# Reducing the continuation to its remaining ternary level

At a maximum up to level s the same estimate applies when a cut has
used no ones. This avoids an induction that would require strict descent.
-/

@[expose] public section
namespace CollatzLocal.Binary
open Finset CollatzPosDens CollatzPosDens.Level.FixedTime

def Peak (s A : ℕ) (M : ℝ) : Prop :=
  ∀ r : ℕ, 0 < r → r ≤ s → ∀ y : ResidueGroup r, IsUnit y →
    (r:ℝ)^A * ‖refLawDft r y‖ ≤ (s:ℝ)^A * M

private lemma actual {s j : ℕ} (h : j < s) (a : ResidueGroup s) (ha : IsUnit a) :
    ∃ y : ResidueGroup (s-j), IsUnit y ∧ refLawDft s (3^j*a) = refLawDft (s-j) y := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le' h.le
  rw [Nat.add_sub_cancel]
  exact ⟨_,ha.map (residueReduction (Nat.le_add_right _ _)),refLawDft_three_pow_mul r j a⟩

theorem residual {s A j : ℕ} {M c : ℝ}
    (hpeak : Peak s A M) (hs : 0 < s) (hc : 0 < c)
    (hj : (j : ℝ) + c * s ≤ s) {a : ResidueGroup s} (ha : IsUnit a) :
    c^A * ‖refLawDft s (3^j*a)‖ ≤ M := by
  have hs' : (0:ℝ) < s := by exact_mod_cast hs
  have ht : (j:ℝ) < s := by linarith only [hj,mul_pos hc hs']
  have hj' : j < s := by exact_mod_cast ht
  obtain ⟨y,hy,he⟩ := actual hj' a ha
  have hv := hpeak (s-j) (by omega) (by omega) y hy
  have hu : (s:ℝ)*c ≤ (↑(s-j):ℝ) := by rw [Nat.cast_sub hj'.le];linarith
  rw [he]
  apply le_of_mul_le_mul_left _ (pow_pos hs' A)
  rw [← _root_.mul_assoc,← _root_.mul_pow]
  exact (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) hu _) (norm_nonneg _)).trans hv

theorem envelope {s A h J : ℕ} {M c : ℝ}
    (hpeak : Peak s A M) (hs : 0 < s) (hc : 0 < c)
    (hj : (J : ℝ) + h + c * s ≤ s) {a : ResidueGroup s} (ha : IsUnit a) :
    (2:ℝ)^h * ‖refLawDft s (3^J*a)‖ * c^A ≤ totalWeight s h (3^J*a) * M := by
  let y := 3^J*a
  have hi : IsUnit ((2:ResidueGroup s)⁻¹^h) := by
    have hu : IsUnit ((2:ResidueGroup s)^h * 2⁻¹^h) := by
      rw [two_pow_mul_inv_two_pow]
      exact isUnit_one
    exact isUnit_of_mul_isUnit_right hu
  have he := congrArg norm (grouped s h y)
  rw [norm_mul,norm_pow,Complex.norm_ofNat] at he
  rw [he]
  apply (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (pow_nonneg hc.le _)).trans
  rw [totalWeight,sum_mul,sum_mul]
  refine sum_le_sum fun j h1 => ?_
  have h2 : j ≤ h := Nat.le_of_lt_succ (mem_range.mp h1)
  have h3 : ((j+J:ℕ):ℝ) + c*s ≤ s := by
    push_cast
    linarith only [hj,show (j:ℝ) ≤ h by exact_mod_cast h2]
  have hv := residual hpeak hs hc h3 (ha.mul hi)
  have hf : 3^j*(y*((2:ResidueGroup s)⁻¹)^h) = 3^(j+J)*(a*((2:ResidueGroup s)⁻¹)^h) := by
    unfold y; rw [pow_add];ring
  rw [norm_mul,hf,_root_.mul_assoc,_root_.mul_comm _ (c^A)]
  exact mul_le_mul_of_nonneg_left hv (norm_nonneg _)

theorem skip (s u : ℕ) (a : ResidueGroup s) :
    (2:ℝ)^u * ‖refLawDft s (2^u*a)‖ ≤
      ∑ w ∈ allWords u, ‖refLawDft s (3^(ones w)*a)‖ := by
  have he := congrArg norm (cut s u (2^u*a))
  rw [norm_mul,norm_pow,Complex.norm_ofNat] at he
  rw [he]
  apply (norm_sum_le _ _).trans
  have h1 : 2^u*a*((2:ResidueGroup s)⁻¹)^u = a := by
    rw [_root_.mul_right_comm, two_pow_mul_inv_two_pow,_root_.one_mul]
  exact sum_le_sum fun w _ => by rw [norm_mul,AddChar.norm_apply,_root_.one_mul,h1]

end CollatzLocal.Binary
end
