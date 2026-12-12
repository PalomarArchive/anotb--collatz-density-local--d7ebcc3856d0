module

public import Level.Five.KrawErrorPhase
public import Level.Five.SwapError
public import Level.Five.KrawPhaseWord
import all Level.Dyadic.Phase
import Mathlib.Data.ZMod.Units

/-!
# Splitting a centered character at a binary cut

The negative sign in the marked Fourier transform gives a negative real
angle and a positive dyadic numerator. The formula on a split word
retains the real rotation of the whole word.
-/

@[expose] public section
namespace CollatzLocal.Five.Marked
open CollatzLocal.Binary CollatzPosDens CollatzPosDens.Level.FixedTime
open scoped Real

noncomputable def angle (s u : ℕ) (a : ℤ) : ℝ :=
  2 * π * (-(2 ^ u * (a : ℝ)) / 3 ^ s)

noncomputable def freq (s h : ℕ) (a : ℤ) : ZMod (2 ^ h) :=
  (3 ^ s : ZMod (2 ^ h))⁻¹ * (a : ZMod (2 ^ h))

noncomputable def prefixPhase (s n : ℕ) (x : ResidueGroup s) (w : BWord) : ℂ :=
  fxChar s (-(x * (num w : ResidueGroup s) * ((2 : ResidueGroup s)⁻¹) ^ n))

theorem norm_prefixPhase (s n : ℕ) (x : ResidueGroup s) (w : BWord) :
    ‖prefixPhase s n x w‖ = 1 := AddChar.norm_apply _ _

theorem angle_le {s u : ℕ} {a : ℤ} (hb : 2 ^ (u + 1) * |a| ≤ (3 : ℤ) ^ s) :
    |angle s u a| ≤ 22 / 7 := by
  apply Kraw.angle_le
  rw [abs_div, abs_neg, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ u),
    abs_of_pos (by positivity : (0 : ℝ) < 3 ^ s), div_le_div_iff₀ (by positivity) (by norm_num),
    one_mul, mul_right_comm, ← pow_succ]
  exact_mod_cast hb

theorem freq_unit (s h : ℕ) {a : ℤ} (ha : Odd a) : IsUnit (freq s h a) := by
  have hu : IsUnit (a : ZMod (2 ^ h)) := by
    rw [ZMod.coe_int_isUnit_iff_isCoprime, Nat.cast_pow, Nat.cast_ofNat]
    exact ha.isCoprime_two.symm.pow_left
  exact (IsUnit.of_mul_eq_one _ (ZMod.inv_mul_of_unit _ ((Kraw.three_unit h).pow s))).mul hu

/-- Equation (3) in the ambient residue ring. -/
theorem prefixPhase_eq {s u h n : ℕ} (hn : n = u + h) {x : ResidueGroup s} {a : ℤ}
    (hx : x = 2 ^ u * (a : ResidueGroup s)) {w : BWord} (hw : w.length = n) :
    prefixPhase s n x w = Swap.rotation (angle s u a) w *
      ZMod.stdAddChar (freq s h a * (num w : ZMod (2 ^ h))) := by
  let V := (3 ^ s : ZMod (2 ^ h))⁻¹
  have hv : V * 3 ^ s = 1 := ZMod.inv_mul_of_unit _ ((Kraw.three_unit h).pow s)
  have he : -(x * (num w : ResidueGroup s) * 2⁻¹ ^ n) =
      ((-a : ℤ) : ResidueGroup s) * (num w : ResidueGroup s) * 2⁻¹ ^ h := by
    rw [hx, hn, pow_add, Int.cast_neg]
    calc
      _ = -(a : ResidueGroup s) * num w * 2⁻¹ ^ h * (2 ^ u * 2⁻¹ ^ u) := by ring
      _ = _ := by rw [two_pow_mul_inv_two_pow, mul_one]
  have hr : 2 * π * ((-a : ℤ) : ℝ) / 3 ^ s * ((num w : ℝ) / 2 ^ h) =
      angle s u a * (boff w : ℝ) := by
    rw [Swap.num_eq_boff, hw, hn, pow_add, angle, Int.cast_neg]
    field_simp
  rw [prefixPhase, he, Binary.phase_split s h (-a) (num w) V hv, hr, Int.cast_neg,
    neg_mul_neg, Swap.rotation, mul_comm]
  rfl

theorem prefixPhase_append {s k M : ℕ} (x : ResidueGroup s) (w v : BWord)
    (hv : v.length = M) :
    prefixPhase s k x w *
        prefixPhase s M (3 ^ ones w * (x * ((2 : ResidueGroup s)⁻¹) ^ k)) v =
      prefixPhase s (k + M) x (w ++ v) := by
  rw [prefixPhase, prefixPhase, prefixPhase, ← AddChar.map_add_eq_mul, Kraw.num_append, hv,
    Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat, pow_add]
  congr 1
  linear_combination (x * num w * 2⁻¹ ^ k) * (two_pow_mul_inv_two_pow s M)

/-- On a prefix and a suffix, the dyadic numerator is multiplied by the prefix power of three. -/
theorem prefixPhase_split {s u h k M : ℕ} (hn : k + M = u + h) (hM : h ≤ M)
    {x : ResidueGroup s} {a : ℤ} (hx : x = 2 ^ u * (a : ResidueGroup s))
    {w v : BWord} (hw : w.length = k) (hv : v.length = M) :
    prefixPhase s k x w *
        prefixPhase s M (3 ^ ones w * (x * ((2 : ResidueGroup s)⁻¹) ^ k)) v =
      Swap.rotation (angle s u a) (w ++ v) *
        ZMod.stdAddChar (freq s h a * 3 ^ ones w * (num v : ZMod (2 ^ h))) := by
  have hz : ((2 ^ M : ℕ) : ZMod (2 ^ h)) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.pow_dvd_pow 2 hM)
  rw [prefixPhase_append x w v hv,
    prefixPhase_eq hn hx (show (w ++ v).length = k + M by rw [List.length_append, hw, hv]),
    Kraw.num_append, hv, Nat.cast_add, Nat.cast_mul, hz, mul_zero, zero_add,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc]

end CollatzLocal.Five.Marked
end
