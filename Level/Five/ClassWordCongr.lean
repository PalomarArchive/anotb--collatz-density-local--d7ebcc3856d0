module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Integer arithmetic for a binary word

The first true bit makes the offset numerator a unit modulo three.
Subtracting the numerator and cancelling a power of three recovers
the full prescribed congruence, including at precision zero.
-/

@[expose] public section
namespace FourRoute

/-- The offset multiplied by the full binary denominator. -/
def classNum : List Bool → ℕ
  | [] => 0
  | false :: w => classNum w
  | true :: w => 2 ^ w.length + 3 * classNum w

private theorem classNum_unit {w : List Bool} (hw : 0 < w.count true) : ¬ 3 ∣ classNum w := by
  induction w with
  | nil => simp at hw
  | cons b w ih =>
    cases b
    · exact ih (by simpa using hw)
    · intro h
      change 3 ∣ 2 ^ w.length + 3 * classNum w at h
      have hd : 3 ∣ 2 ^ w.length := by omega
      exact (show ¬ (3 : ℕ) ∣ 2 by decide) (Nat.prime_three.dvd_of_dvd_pow hd)

/-- An input residue for the prescribed source class a modulo 3^k. -/
noncomputable def classResidue (d k a : ℕ) (w : List Bool) : ZMod (3 ^ (d + k)) :=
  ((2 : ZMod (3 ^ (d + k))) ^ (2 * d))⁻¹ * ((classNum w + 3 ^ d * a : ℕ) :
    ZMod (3 ^ (d + k)))

theorem classResidue_spec (d k a : ℕ) (w : List Bool) :
    (2 : ZMod (3 ^ (d + k))) ^ (2 * d) * classResidue d k a w =
      ((classNum w + 3 ^ d * a : ℕ) : ZMod (3 ^ (d + k))) := by
  have hc : Nat.Coprime 2 (3 ^ (d + k)) := Nat.Coprime.pow_right _ (by decide)
  have hu : IsUnit (2 : ZMod (3 ^ (d + k))) := by
    simpa using (ZMod.isUnit_iff_coprime 2 (3 ^ (d + k))).2 hc
  rw [classResidue, ← mul_assoc, ZMod.mul_inv_of_unit _ (hu.pow _), one_mul]

private theorem classResidue_mod {d k a v : ℕ} {w : List Bool}
    (h : (v : ZMod (3 ^ (d + k))) = classResidue d k a w) :
    2 ^ (2 * d) * v ≡ classNum w + 3 ^ d * a [MOD 3 ^ (d + k)] := by
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, h]
  exact classResidue_spec d k a w

/-- With at least one odd letter the prescribed input is a ternary unit. -/
theorem classResidue_unit_of_count {d k a : ℕ} {w : List Bool}
    (hd : 0 < d) (dw : w.count true = d) :
    ¬ 3 ∣ (classResidue d k a w).val := by
  intro h
  have hm := classResidue_mod (ZMod.natCast_zmod_val (classResidue d k a w))
  have hdiv : 3 ∣ classNum w + 3 ^ d * a :=
    (hm.dvd_iff (dvd_pow_self 3 (by omega))).mp (dvd_mul_of_dvd_right h _)
  have hpow : 3 ∣ 3 ^ d * a := dvd_mul_of_dvd_left (dvd_pow_self 3 hd.ne') _
  exact classNum_unit (show 0 < w.count true by rwa [dw]) (by omega)

/-- Solve the integer equation before using the binary word dynamics. -/
theorem classResidue_lift_num {d k a v : ℕ} {w : List Bool}
    (hlt : classNum w < 2 ^ (2 * d)) (hv : 0 < v)
    (he : (v : ZMod (3 ^ (d + k))) = classResidue d k a w) :
    ∃ x : ℕ, 2 ^ (2 * d) * v = classNum w + 3 ^ d * x ∧
      (x : ZMod (3 ^ k)) = (a : ZMod (3 ^ k)) := by
  have hle := hlt.le.trans (Nat.le_mul_of_pos_right _ hv)
  have hm : 2 ^ (2 * d) * v - classNum w ≡ 3 ^ d * a [MOD 3 ^ (d + k)] := by
    apply Nat.ModEq.add_left_cancel' (classNum w)
    rw [Nat.add_sub_of_le hle]
    exact classResidue_mod he
  rw [pow_add] at hm
  have hd : 3 ^ d ∣ 2 ^ (2 * d) * v - classNum w :=
    (hm.dvd_iff (dvd_mul_right (3 ^ d) (3 ^ k))).mpr (dvd_mul_right _ _)
  obtain ⟨x, hx⟩ := hd
  refine ⟨x, ?_, ?_⟩
  · rw [← hx, Nat.add_sub_of_le hle]
  · rw [hx] at hm
    rw [ZMod.natCast_eq_natCast_iff]
    exact Nat.ModEq.mul_left_cancel' (by positivity : (3 : ℕ) ^ d ≠ 0) hm

/-- The cleared numerators agree if they fit below the modulus. -/
theorem classResidue_num_eq {d k a : ℕ} {u w : List Bool}
    (hu : classNum u < 3 ^ (d + k)) (hw : classNum w < 3 ^ (d + k))
    (he : classResidue d k a u = classResidue d k a w) :
    classNum u = classNum w := by
  have h := classResidue_spec d k a u
  rw [he, classResidue_spec, Nat.cast_add, Nat.cast_add] at h
  have hm := (ZMod.natCast_eq_natCast_iff _ _ _).mp (add_right_cancel h.symm)
  rwa [Nat.ModEq, Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hw] at hm

end FourRoute
end
