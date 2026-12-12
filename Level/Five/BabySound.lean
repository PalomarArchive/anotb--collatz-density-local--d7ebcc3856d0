module

public import Level.Five.BabyEstimate

/-!
# Soundness of the initial-depth test for arbitrary marks

Unrolling a checked trajectory pays every exit at its own stopping
time and all remaining counts at its final cut. Different frequencies
may use different numbers of steps. The same bound applies to all
marks of modulus at most one.
-/

@[expose] public section

namespace CollatzLocal.Five.Baby

open CollatzPosDens Marked

theorem verify_sound {d a t : ℕ} (hd : 0 < d) (hd' : d ≤ 4) {x : ResidueGroup d}
    (hx : x = -(a : ResidueGroup d)) {r : Row} {rs : List Row}
    (hv : verify d a t r rs = true) {f : ℕ → ℂ} (hf : Bounded f) :
    2 * ‖value d t x f r‖ ≤ (bill d r rs : ℝ) / D := by
  induction rs generalizing t r with
  | nil =>
    rw [verify] at hv
    refine (mul_le_mul_of_nonneg_left (final_row hv t x hf)
      (by norm_num : (0 : ℝ) ≤ 2)).trans_eq ?_
    rw [bill, Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc]
  | cons q rs ih =>
    rw [verify, Bool.and_eq_true, Bool.and_eq_true] at hv
    have hu := row_step hd hd' hx hv.1.1 hv.1.2 hf
    refine hu.trans ((add_le_add (add_le_add (ih hv.2) le_rfl) le_rfl).trans_eq ?_)
    rw [bill]
    push_cast
    ring

theorem Certified.bound {d a : ℕ} (h : Certified d a) (hd : 0 < d) (hd' : d ≤ 4)
    {x : ResidueGroup d} (hx : x = -(a : ResidueGroup d)) {f : ℕ → ℂ} (hf : Bounded f) :
    ‖dft d x f‖ ≤ (budget d : ℝ) / (2 * D) := by
  obtain ⟨rs, hrs⟩ := h
  rw [certificate, Bool.and_eq_true, decide_eq_true_eq] at hrs
  have hu := verify_sound hd hd' hx hrs.1 hf
  rw [initial hd] at hu
  have hv := hu.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr hrs.2) D_pos.le)
  rw [div_mul_eq_div_div_swap, le_div_iff₀ (by norm_num), mul_comm]
  exact hv

/-- The negative input residue is enumerated directly, even for complex marks. -/
theorem Covers.bound {d : ℕ} (h : Covers d 0 (3 ^ d)) (hd : 0 < d) (hd' : d ≤ 4) :
    Bound d ((budget d : ℝ) / (2 * D)) := by
  intro x hx f hf
  have hu : ¬ 3 ∣ (-x).val := (isResidueUnit_iff_isUnit hd (-x)).mpr hx.neg
  have hc := h (-x).val (Nat.zero_le _) (val_lt_three_pow _) hu
  exact hc.bound hd hd' (by rw [ZMod.natCast_zmod_val, neg_neg]) hf

end CollatzLocal.Five.Baby
end
