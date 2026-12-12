module

public import Level.Five.PrefixCrestLive
public import Level.Five.KrawError

/-!
# Whole-block estimates for a marked character

The two charges from the oscillatory sum concern the retained counts.
The final binomial average pays the remaining counts at their own prices.
-/

@[expose] public section
namespace CollatzLocal.Five.Marked
open Finset CollatzPosDens CollatzPosDens.Level.FixedTime CrestCount

theorem block_bound {s u r k M : ℕ} (hn : k + M = u + (r + 1))
    (hM : 63 ≤ M) (hr : 2 ≤ r) (hp : M < 2 ^ (r - 1)) (hR : 3 * r < 2 * M - 3)
    {x : ResidueGroup s} {a : ℤ} (hx : x = 2 ^ u * (a : ResidueGroup s))
    (ha : Odd a) (hb : 2 ^ (u + 1) * |a| ≤ (3 : ℤ) ^ s)
    {f : ℕ → ℂ} (hf : Bounded f) {P : ℝ} (hP : 0 ≤ P)
    {T : Set ℕ} (hT : ∀ j, j ≤ k + M → j ∈ T → j < s)
    (off : ℕ → ℝ) (hoff : ∀ j, j ≤ k + M → 0 ≤ off j)
    (hbad : ∀ j, j ≤ k + M → j ∉ T → P * price s (k + M) j x f ≤ off j)
    {ι : Type*} {I : Finset ι} (hI : I.Nonempty) (c z : ι → ℝ)
    (hc : ∀ i ∈ I, 0 ≤ c i) (hz : ∀ i ∈ I, 1 ≤ z i) (ht : ∀ i ∈ I, z i ≤ 41 / 40)
    (hgood : ∀ j, j ≤ k + M → j ∈ T →
      P * price s (k + M) j x f ≤ I.sup' hI (fun i => c i * z i ^ j)) :
    P * ‖dft s x f‖ ≤
      L M (r + 1) * Real.sqrt (∑ i ∈ I, c i ^ 2 * S (z i) ^ k * Tilt.J (z i) ^ M) +
      (∑ i ∈ I, 30 * 0.9692 ^ k * c i * Kraw.Z (z i) ^ (k + M)) + avg (k + M) off := by
  refine (retained_block hn hx hf hP hT off hoff hbad).trans (add_le_add ?_ le_rfl)
  refine Kraw.block_rotation_retained (k := k) hM hr hp hR (freq_unit s _ ha)
    (angle_le hb) hI c z hc hz ht ?_
  intro j hj hjT
  rw [norm_scaled (hT j hj hjT) _ _ _ hP]
  exact hgood j hj hjT

/-- Constant retained price, used for the unbounded range of skips. -/
theorem block_constant {s u r k M : ℕ} (hn : k + M = u + (r + 1))
    (hM : 63 ≤ M) (hr : 2 ≤ r) (hp : M < 2 ^ (r - 1)) (hR : 3 * r < 2 * M - 3)
    {x : ResidueGroup s} {a : ℤ} (hx : x = 2 ^ u * (a : ResidueGroup s))
    (ha : Odd a) (hb : 2 ^ (u + 1) * |a| ≤ (3 : ℤ) ^ s)
    {f : ℕ → ℂ} (hf : Bounded f) {P : ℝ} (hP : 0 ≤ P)
    {T : Set ℕ} (hT : ∀ j, j ≤ k + M → j ∈ T → j < s)
    (off : ℕ → ℝ) (hoff : ∀ j, j ≤ k + M → 0 ≤ off j)
    (hbad : ∀ j, j ≤ k + M → j ∉ T → P * price s (k + M) j x f ≤ off j)
    {C : ℝ} (hC : 0 ≤ C) (hgood : ∀ j, j ≤ k + M → j ∈ T → P * price s (k + M) j x f ≤ C) :
    P * ‖dft s x f‖ ≤ C * (L M (r + 1) + 30 * 0.9692 ^ k) + avg (k + M) off := by
  have h := block_bound hn hM hr hp hR hx ha hb hf hP hT off hoff hbad
    (I := {(0 : ℕ)}) (singleton_nonempty _) (fun _ => C) (fun _ => 1)
    (fun _ _ => hC) (fun _ _ => le_rfl) (fun _ _ => by norm_num)
    (fun j hj hjT => by simpa using hgood j hj hjT)
  simp [show S 1 = 1 by norm_num [S], show Tilt.J 1 = 1 by norm_num [Tilt.J],
    show Kraw.Z 1 = 1 by norm_num [Kraw.Z], Real.sqrt_sq hC] at h
  exact h.trans_eq (by ring)

end CollatzLocal.Five.Marked
end
