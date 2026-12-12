module

public import Level.Five.FirstMass

/-!
# A threshold test on the initial cylinder

A word in either of the first two families starts with the same
eight ternary digits in its offset. This support restriction lets us
take the mean on the cylinder, then return to the whole residue group.
-/

@[expose] public section
namespace CollatzLocal.Five.Initial

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime
open CollatzPosDens.Level.FixedTime.Sched

variable {q : ℕ} {σ : Sched}

private theorem force_valid (hq : 8 ≤ q) {y : ResidueGroup q} {n : ℤ}
    (hyn : y = (n : ResidueGroup q)) {u : BWord} (h8 : 8 ≤ ones u)
    (hpr : prefixResidue 8 (bgeom u) = r6275)
    (hv : BValid (n : ℚ) u) : residueReduction hq y = r6275 := by
  rw [hyn, residueReduction_intCast, ← hpr, ← dyadicRed_boff_eq_prefixResidue h8]
  obtain ⟨s, hs⟩ := bvalid_iff_exists_int.1 hv
  obtain ⟨m, hm⟩ := boff_mul_two_pow u
  have hX : (2 ^ u.length * n : ℤ) = 3 ^ ones u * s + m := by
    have h := affine_identity u n
    have : (2 ^ u.length * n : ℚ) = 3 ^ ones u * s + m := by
      rw [← hm, ← bwt_mul_two_pow u, ← hs]
      linear_combination (2 : ℚ) ^ u.length * h
    exact_mod_cast this
  rw [dyadicRed_boff 8 u hm]
  have h3 : (3 : ResidueGroup 8) ^ ones u = 0 := by
    rw [← Nat.sub_add_cancel h8, pow_add, three_pow_self_residueGroup, mul_zero]
  have hX8 : (2 : ResidueGroup 8) ^ u.length * (n : ResidueGroup 8) = (m : ResidueGroup 8) := by
    have := congrArg (fun z : ℤ => (z : ResidueGroup 8)) hX
    push_cast at this
    rw [this, h3, zero_mul, zero_add]
  have h2 := two_pow_mul_inv_two_pow 8 u.length
  linear_combination (-(n : ResidueGroup 8)) * h2 + 2⁻¹ ^ u.length * hX8

theorem support (hi : Initial σ) (hq : 99652 ≤ q) (y : ResidueGroup q)
    (hy : residueReduction (by omega : 8 ≤ q) y ≠ r6275)
    (j : ℕ) (hj : j ≤ 1) : groupMass q (σ.fam j) y = 0 := by
  have hyn : y = (y.val : ResidueGroup q) := (ZMod.natCast_zmod_val y).symm
  rw [hyn, groupMass_cast]
  · refine sum_eq_zero fun w hw => ?_
    unfold rawTerm
    split_ifs with hv
    · exfalso
      apply hy
      let n := (y.val : ℤ)
      have he : y = (n : ResidueGroup q) := by simp [n]
      have hvalid : BValid (n : ℚ) w := by simpa [n] using hv
      have hfirst {u : BWord} (hu : u ∈ σ.fam 0) (h : BValid (n : ℚ) u) :
          residueReduction (by omega : 8 ≤ q) y = r6275 := by
        obtain ⟨_, hl, _, _, hd⟩ := hi.first_shape hu
        exact force_valid _ he (by omega : 8 ≤ ones u) hd h
      interval_cases j
      · exact hfirst hw hvalid
      · obtain ⟨u, hu, v, _, rfl⟩ := second_split hw
        exact hfirst hu (bvalid_append_iff.mp hvalid).1
    · rfl
  · intro w hw
    interval_cases j
    · exact (hi.first_shape hw).2.2.1.trans (by omega)
    · exact (hi.second_counts hw).2.2.trans hq

noncomputable def charge (σ : Sched) (q : ℕ) (y : ResidueGroup q) : ℝ :=
  groupMass q (σ.fam 1) y - 0.18 * groupMass q (σ.fam 0) y

theorem charge_mean (hi : Initial σ) (hq : 99652 ≤ q) :
    0.70 ≤ 3 ^ 8 * residueAvg q (charge σ q) := by
  have h0 := groupMass_mean (q := q) (V := σ.fam 0)
    (fun _ hw => (hi.first_shape hw).2.2.1.trans (by omega))
  have h1 := groupMass_mean (q := q) (V := σ.fam 1)
    (fun _ hw => (hi.second_counts hw).2.2.trans hq)
  have he : residueAvg q (charge σ q) =
      residueAvg q (groupMass q (σ.fam 1)) - 0.18 * residueAvg q (groupMass q (σ.fam 0)) := by
    simp only [charge, residueAvg_def, sum_sub_distrib, ← mul_sum]
    ring
  rw [he, h1, h0]
  exact hi.mean

theorem cylinder_count (hq : 8 ≤ q) (f : ResidueGroup q → ℝ)
    (hm : 0.70 ≤ 3 ^ 8 * residueAvg q f)
    (hs : ∀ y, residueReduction hq y ≠ r6275 → f y = 0)
    (hu : ∀ y, f y ≤ 10800) :
    3 ^ q ≤ 2 ^ 30 *
      #{y : ResidueGroup q | residueReduction hq y = r6275 ∧ 0.62 ≤ f y} := by
  let F := univ.filter (fun y : ResidueGroup q => residueReduction hq y = r6275)
  let S := F.filter (fun y => 0.62 ≤ f y)
  have he : (3 : ℝ)^q = 3 ^ 8 * (F.card : ℝ) := by
    have hc : F.card = 3 ^ (q - 8) := card_filter_residueReduction_eq hq r6275
    rw [hc, Nat.cast_pow, Nat.cast_ofNat, ← pow_add, Nat.add_sub_of_le hq]
  have hsum : ∑ y ∈ F, f y = ∑ y, f y := by
    apply sum_filter_of_ne
    intro y _ hy
    exact of_not_not (fun h => hy (hs y h))
  have htot : 0.70 * (3 : ℝ)^q ≤ 3 ^ 8 * ∑ y, f y := by
    rw [residueAvg_def, ← div_eq_inv_mul, ← mul_div_assoc, le_div_iff₀ (by positivity)] at hm
    exact hm
  have hb : ∑ y, f y ≤ (F.card : ℝ) * 0.62 + (S.card : ℝ) * 10800 := by
    rw [← hsum]
    calc
      _ ≤ ∑ y ∈ F, (0.62 + if 0.62 ≤ f y then (10800 : ℝ) else 0) := by
        refine sum_le_sum fun y _ => ?_
        split <;> linarith [hu y]
      _ = _ := by
        rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have h : (3 : ℝ)^q ≤ 2^30 * (S.card : ℝ) := by
    linarith only [he, htot, hb, Nat.cast_nonneg (α := ℝ) S.card]
  have hc : 3 ^ q ≤ 2 ^ 30 * S.card := by exact_mod_cast h
  simpa only [S, F, filter_filter] using hc

end CollatzLocal.Five.Initial
end
