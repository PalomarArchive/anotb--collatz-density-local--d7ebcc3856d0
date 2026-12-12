module

public import Level.Dyadic.Core
public import CollatzPosDens.Mixing.MxDftReduction

/-!
# Cutting the reference Fourier transform at a fixed number of bits

The binary stationarity relation first gives an exact two-term recurrence.
Iterating it preserves the frequency in the original residue ring, even if
the number of ones in a branch reaches the ternary depth.
-/

@[expose] public section
namespace CollatzLocal.Binary
open Finset CollatzPosDens CollatzPosDens.Level.FixedTime

private theorem cut_mass (q : ℕ) (y : ResidueGroup (q + 1)) :
    (2 : ℂ) * ((refLaw (q + 1) y).toReal : ℂ) =
      ((refLaw (q + 1) (2 * y)).toReal : ℂ) +
        ∑ z ∈ univ.filter (fun z => refStep q 1 z = y), ((refLaw q z).toReal : ℂ) := by
  have hsum : ∑ z ∈ univ.filter (fun z => refStep q 1 z = y), refLaw q z ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun z _ => refLaw_ne_top _ z
  rw [refLaw_succ_binary q y, ENNReal.toReal_add (ENNReal.mul_ne_top (by simp) hsum)
    (ENNReal.mul_ne_top (by simp) (refLaw_ne_top _ _)), ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_sum (fun z _ => refLaw_ne_top _ z), ENNReal.toReal_inv,
    ENNReal.toReal_ofNat]
  push_cast
  ring

private theorem cut_zero_bit (s : ℕ) (x : ResidueGroup s) :
    ∑ y : ResidueGroup s, ((refLaw s (2 * y)).toReal : ℂ) * fxChar s (-(x * y)) =
      refLawDft s (x * 2⁻¹) := by
  rw [refLawDft_apply]
  refine Fintype.sum_equiv (Units.mulLeft (isUnit_two_residueGroup s).unit) _ _ fun y => ?_
  change _ = ((refLaw s (2 * y)).toReal : ℂ) * fxChar s (-(x * 2⁻¹ * (2 * y)))
  have h : x * 2⁻¹ * (2 * y) = x * y := by
    linear_combination (x * y) * (ZMod.mul_inv_of_unit _ (isUnit_two_residueGroup s))
  rw [h]

private theorem cut_one_char (q : ℕ) (x : ResidueGroup (q + 1)) (z : ResidueGroup q) :
    fxChar (q + 1) (-(x * refStep q 1 z)) =
      fxChar (q + 1) (-(x * 2⁻¹)) *
        fxChar q (-(residueReduction (Nat.le_add_right q 1) (x * 2⁻¹) * z)) := by
  have he : -(x * refStep q 1 z) =
      -(x * 2⁻¹) + 3 ^ 1 * (-(x * 2⁻¹ * (z.val : ResidueGroup (q + 1)))) := by
    rw [refStep_eq]
    ring
  rw [he, AddChar.map_add_eq_mul, fxChar_three_pow_mul,
    map_neg (residueReduction (Nat.le_add_right q 1)),
    map_mul (residueReduction (Nat.le_add_right q 1)), residueReduction_natCast,
    ZMod.natCast_zmod_val]

private theorem cut_one_bit (q : ℕ) (x : ResidueGroup (q + 1)) :
    ∑ y : ResidueGroup (q + 1),
      (∑ z ∈ univ.filter (fun z => refStep q 1 z = y), ((refLaw q z).toReal : ℂ)) *
        fxChar (q + 1) (-(x * y)) =
      fxChar (q + 1) (-(x * 2⁻¹)) * refLawDft (q + 1) (3 * (x * 2⁻¹)) := by
  have hr := refLawDft_three_pow_mul q 1 (x * 2⁻¹)
  rw [pow_one] at hr
  rw [hr, refLawDft_apply, mul_sum, ← sum_fiberwise univ (refStep q 1)]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun z hz => ?_
  rw [← (mem_filter.mp hz).2, cut_one_char]
  ring

/-- Split the reference transform according to the first bit. -/
theorem cut_step (s : ℕ) (x : ResidueGroup s) :
    2 * refLawDft s x = refLawDft s (x * 2⁻¹) +
      fxChar s (-(x * 2⁻¹)) * refLawDft s (3 * (x * 2⁻¹)) := by
  cases s with
  | zero =>
    have hx : x = 0 := by
      rw [← ZMod.natCast_zmod_val x, ZMod.natCast_eq_zero_iff]
      simp
    simp [hx, two_mul]
  | succ q =>
    rw [refLawDft_apply (q + 1) x, mul_sum]
    simp_rw [← _root_.mul_assoc (2 : ℂ), cut_mass, _root_.add_mul]
    rw [sum_add_distrib, cut_zero_bit, cut_one_bit]

/-- Expand the first `t` bits. Each branch has a phase determined by its
numerator, and a remaining frequency determined by its number of ones. -/
theorem cut (s t : ℕ) (x : ResidueGroup s) :
    (2 : ℂ) ^ t * refLawDft s x = ∑ w ∈ allWords t,
      fxChar s (-(x * (num w : ResidueGroup s) * ((2 : ResidueGroup s)⁻¹) ^ t)) *
        refLawDft s (3 ^ (ones w) * (x * ((2 : ResidueGroup s)⁻¹) ^ t)) := by
  induction t generalizing x with
  | zero => simp [allWords, num]
  | succ t ih =>
    have hinj : Function.Injective (fun p : Bool × BWord => p.1 :: p.2) := by
      intro p q h
      simp only [List.cons.injEq] at h
      exact Prod.ext h.1 h.2
    rw [pow_succ (2 : ℂ), _root_.mul_assoc, cut_step, _root_.mul_add,
      _root_.mul_left_comm ((2 : ℂ) ^ t) (fxChar s _), ih, ih, mul_sum,
      _root_.add_comm, allWords, sum_image (fun p _ q _ h => hinj h), sum_product,
      Fintype.sum_bool]
    congr 1
    · refine sum_congr rfl fun w hw => ?_
      have ho : ones (true :: w) = ones w + 1 := by simp [ones]
      have hp : -(x * 2⁻¹) + -(3 * (x * 2⁻¹) * (num w : ResidueGroup s) * 2⁻¹ ^ t) =
          -(x * (2 ^ t + 3 * (num w : ResidueGroup s)) * 2⁻¹ ^ (t + 1)) := by
        rw [pow_succ]
        linear_combination (x * 2⁻¹) * (two_pow_mul_inv_two_pow s t)
      have hf : 3 ^ ones w * (3 * (x * 2⁻¹) * 2⁻¹ ^ t) =
          3 ^ (ones w + 1) * (x * 2⁻¹ ^ (t + 1)) := by ring
      rw [← _root_.mul_assoc, ← AddChar.map_add_eq_mul, hp, hf, num, mem_allWords.mp hw,
        ho, Nat.cast_add, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat]
    · refine sum_congr rfl fun w _ => ?_
      have ho : ones (false :: w) = ones w := by simp [ones]
      have hp : x * 2⁻¹ * (num w : ResidueGroup s) * 2⁻¹ ^ t =
          x * (num w : ResidueGroup s) * 2⁻¹ ^ (t + 1) := by ring
      have hf : x * 2⁻¹ * 2⁻¹ ^ t = x * 2⁻¹ ^ (t + 1) := by ring
      rw [num, ho, hp, hf]

end CollatzLocal.Binary
end
