module

public import Level.Five.ClassWordCongr
public import Level.FixedTime.Word

/-!
# Binary words prescribing a source class

Clearing the binary denominator gives a natural offset. A congruence
for this offset prescribes the source modulo a further power of three.
Below the packing bound the congruence recovers the offset exactly.
-/

@[expose] public section
namespace FourRoute

open CollatzPosDens.Level.FixedTime

theorem classNum_eq (w : BWord) : (classNum w : ℚ) = boff w * 2 ^ w.length := by
  induction w with
  | nil => simp [classNum, boff]
  | cons b w ih =>
    cases b <;> simp only [classNum, boff, Bool.false_eq_true, ↓reduceIte,
      List.length_cons, pow_succ, Nat.cast_add, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_ofNat, ih] <;> ring

theorem classNum_lt {w : BWord} (hw : boff w < 1) : classNum w < 2 ^ w.length := by
  have h : (classNum w : ℚ) < (2 : ℚ) ^ w.length := by
    rw [classNum_eq]
    exact (mul_lt_mul_of_pos_right hw (by positivity : (0 : ℚ) < 2 ^ w.length)).trans_eq
      (one_mul _)
  exact_mod_cast h

/-- The input residue is a ternary unit for a positive prescribed odd count. -/
theorem classResidue_unit {d k a : ℕ} {w : BWord} (hd : 0 < d) (dw : ones w = d) :
    ¬ 3 ∣ (classResidue d k a w).val :=
  classResidue_unit_of_count hd dw

private theorem bsrc_of_classNum {d v x : ℕ} {w : BWord}
    (lw : w.length = 2 * d) (dw : ones w = d)
    (he : 2 ^ (2 * d) * v = classNum w + 3 ^ d * x) :
    bsrc w v = x := by
  have h : (2 : ℚ) ^ (2 * d) * v = (classNum w : ℚ) + 3 ^ d * x := by
    exact_mod_cast he
  have hb := bwt_mul_two_pow w
  rw [lw, dw] at hb
  rw [classNum_eq, lw, ← hb] at h
  apply mul_left_cancel₀ (bwt_pos w).ne'
  apply mul_left_cancel₀ (by positivity : (2 : ℚ) ^ (2 * d) ≠ 0)
  linear_combination h - (2 : ℚ) ^ (2 * d) * (affine_identity w v)

/-- A positive representative has integral source in the prescribed class. -/
theorem classResidue_source {d k a v : ℕ} {w : BWord}
    (lw : w.length = 2 * d) (dw : ones w = d) (ow : boff w < 1) (hv : 0 < v)
    (he : (v : ZMod (3 ^ (d + k))) = classResidue d k a w) :
    ∃ x : ℕ, bsrc w v = x ∧ (x : ZMod (3 ^ k)) = (a : ZMod (3 ^ k)) := by
  have hlt := classNum_lt ow
  rw [lw] at hlt
  obtain ⟨x, hx, ha⟩ := classResidue_lift_num hlt hv he
  exact ⟨x, bsrc_of_classNum lw dw hx, ha⟩

/-- Below the modulus bound, equal residues force equality of the integer
offsets. A common positive input then has the same source for both words. -/
theorem classResidue_inj {d k a : ℕ} (hsize : 2 ^ (2 * d) < 3 ^ (d + k))
    {u w : BWord} (lu : u.length = 2 * d) (du : ones u = d) (ou : boff u < 1)
    (lw : w.length = 2 * d) (dw : ones w = d) (ow : boff w < 1)
    (he : classResidue d k a u = classResidue d k a w) : u = w := by
  let v := (classResidue d k a u).val + 3 ^ (d + k)
  have hv : 0 < v := by unfold v; positivity
  have hu : (v : ZMod (3 ^ (d + k))) = classResidue d k a u := by
    unfold v
    rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_self, add_zero]
  have h1 := classNum_lt ou
  have h2 := classNum_lt ow
  rw [lu] at h1
  rw [lw] at h2
  have hnum := classResidue_num_eq (h1.trans hsize) (h2.trans hsize) he
  obtain ⟨x, hx, _⟩ := classResidue_lift_num h1 hv hu
  have su := bsrc_of_classNum lu du hx
  rw [hnum] at hx
  exact eq_of_bsrc_eq hv (lu.trans lw.symm) su (bsrc_of_classNum lw dw hx)

end FourRoute
end
