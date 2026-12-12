module

public import Level.Dyadic.Phase

/-!
# Uniform phase error on the retained words

Five powers of three cost at most eight powers of two. The retained
counts therefore leave a reserve of a hundred binary digits for the
real rotation, including the growth across the following block.
-/

@[expose] public section
namespace CollatzLocal.Binary
open CollatzPosDens CollatzPosDens.Level.FixedTime

private theorem long_growth {j u : ℕ} (hj : 8 * j ≤ 5 * (u - 100)) :
    (3:ℝ)^j ≤ 2^(u-100) := by
  refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 5 ≠ 0)).mp ?_
  calc ((3:ℝ)^j)^5 = (3^5)^j := by rw [← pow_mul, Nat.mul_comm, pow_mul]
    _ ≤ ((2:ℝ)^8)^j := pow_le_pow_left₀ (by positivity) (by norm_num) _
    _ = 2^(8*j) := (pow_mul _ _ _).symm
    _ ≤ 2^((u-100)*5) := pow_le_pow_right₀ (by norm_num) (by omega)
    _ = _ := pow_mul _ _ _

private theorem long_angle {s u h j : ℕ} {a : ℤ}
    (hb : 2 ^ (u + 1) * |a| ≤ (3 : ℤ) ^ s) (hu : 100 ≤ u)
    (hj : 8 * j ≤ 5 * (u - 100)) (hh' : h ≤ 21) :
    8 * |((-(3^j * a) : ℤ) : ℝ)| / 3^s * (3/2:ℝ)^h ≤ 1/100000 := by
  have hc : (2:ℝ)^(u+1) * |(a:ℝ)| ≤ 3^s := by exact_mod_cast hb
  have ht : (2:ℝ)^101 * (3^j * |(a:ℝ)|) ≤ 3^s := by
    calc _ ≤ (2:ℝ)^101 * (2^(u-100) * |(a:ℝ)|) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (long_growth hj)
                (abs_nonneg _)) (by positivity)
      _ = 2^(u+1) * |(a:ℝ)| := by
        rw [← _root_.mul_assoc, ← pow_add, show 101 + (u-100) = u+1 by omega]
      _ ≤ _ := hc
  have hs : 8 * |((-(3^j * a) : ℤ) : ℝ)| / 3^s ≤ 8 / (2:ℝ)^101 := by
    rw [Int.cast_neg, abs_neg, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, abs_mul,
      abs_of_pos (by positivity : (0:ℝ) < 3^j), div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [ht]
  have hp : (3/2:ℝ)^h ≤ (3/2:ℝ)^21 := pow_le_pow_right₀ (by norm_num) hh'
  exact (mul_le_mul hs hp (by positivity) (by positivity)).trans (by norm_num)

/-- The minus sign in the packet cancels the minus sign of the inverse lift. -/
theorem long_phase_retained {s u h j : ℕ} {a : ℤ}
    (hb : 2 ^ (u + 1) * |a| ≤ (3 : ℤ) ^ s) (hu : 100 ≤ u)
    (hj : 8 * j ≤ 5 * (u - 100)) (hh' : h ≤ 21)
    (V : ZMod (2 ^ h)) (hV : V * 3 ^ s = 1) (w : BWord) (hw : w.length = h) :
    ‖fxChar s (-(3^j * (a : ResidueGroup s) * (num w : ResidueGroup s) *
        ((2 : ResidueGroup s)⁻¹)^h)) -
      ZMod.stdAddChar ((V * (a : ZMod (2^h)) * 3^j) * (num w : ZMod (2^h)))‖ ≤
        1/100000 := by
  have h₁ : ((-(3^j * a) : ℤ) : ResidueGroup s) * (num w : ResidueGroup s) *
      ((2 : ResidueGroup s)⁻¹)^h =
      -(3^j * (a : ResidueGroup s) * (num w : ResidueGroup s) * ((2 : ResidueGroup s)⁻¹)^h) := by
    push_cast
    ring
  have h₂ : -V * ((-(3^j * a) : ℤ) : ZMod (2^h)) = V * (a : ZMod (2^h)) * 3^j := by
    push_cast
    ring
  have ht := (long_phase s h (-(3^j * a)) w hw V hV).trans (long_angle hb hu hj hh')
  rwa [h₁, h₂] at ht

end CollatzLocal.Binary
end
