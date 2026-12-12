module

public import Level.Five.SwapErrorPhase
public import Level.Five.SwapWordExchange
public import Level.Dyadic.Group
import Level.Six.AnglePhase
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# A single swap at a short modular cut

For a centered numerator with exactly k + m − 1 trailing zero bits,
the k-bit shift and the m-bit packet leave one modular half. Its
character is the sign of the last bit times a real rotation. The
centering inequality gives precisely the required Lipschitz constant.
-/

@[expose] public section

namespace CollatzLocal.Five.Swap

open Finset CollatzLocal.Binary CollatzPosDens CollatzPosDens.Level.FixedTime
open scoped Real

/-- The integer centering hypothesis enforces the least depth of the scalar table. -/
theorem s0_centered {s n : ℕ} {a : ℤ} (hs : 15 ≤ s) (ha : Odd a)
    (hb : 2 ^ n * |a| ≤ (3 : ℤ) ^ s) : s0 n ≤ s := by
  have hn : a ≠ 0 := by rintro rfl; simp at ha
  have ha' : 1 ≤ |a| := by have := abs_pos.mpr hn; omega
  have hl : (2 : ℤ) ^ n ≤ 3 ^ s := (le_mul_of_one_le_right (by positivity) ha').trans hb
  have hl' : (2 : ℕ) ^ n ≤ 3 ^ s := by exact_mod_cast hl
  have h : 200 * n < 317 * s := by
    apply (Nat.pow_lt_pow_iff_right (by decide : (1 : ℕ) < 2)).mp
    rw [Nat.mul_comm 200, pow_mul]
    refine lt_of_le_of_lt (Nat.pow_le_pow_left hl' 200) ?_
    rw [← pow_mul, Nat.mul_comm s 200, pow_mul, pow_mul]
    exact Nat.pow_lt_pow_left (by decide +kernel) (by omega)
  unfold s0
  omega

theorem num_eq_boff (v : BWord) : (num v : ℝ) = (boff v : ℝ) * 2 ^ v.length := by
  induction v with
  | nil => simp [num, boff]
  | cons b v ih =>
    cases b <;> simp only [num, boff, List.length_cons, Bool.false_eq_true, ↓reduceIte,
      Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ih, pow_succ] <;>
      push_cast <;> ring

noncomputable def coefficient (s m j : ℕ) (a : ℤ) : ℝ :=
  π * (-(3 ^ j * (a : ℝ))) * 2 ^ m / 3 ^ s

theorem coefficient_le {s m k : ℕ} {a : ℤ} (hb : 2 ^ (k + m) * |a| ≤ (3 : ℤ) ^ s)
    (j : ℕ) : |coefficient s m j a| ≤ 22 / 7 * 3 ^ j / 2 ^ k := by
  have hc : (2 : ℝ) ^ m * |(a : ℝ)| / 3 ^ s ≤ 1 / 2 ^ k := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    calc
      _ = 2 ^ (k + m) * |(a : ℝ)| := by rw [pow_add]; ring
      _ ≤ _ := by exact_mod_cast hb
  have hp : π ≤ 22 / 7 := Real.pi_lt_d4.le.trans (by norm_num)
  rw [coefficient, abs_div, abs_mul, abs_mul, abs_neg, abs_mul, abs_of_pos Real.pi_pos,
    abs_of_pos (by positivity : (0 : ℝ) < 3 ^ j),
    abs_of_pos (by positivity : (0 : ℝ) < 2 ^ m),
    abs_of_pos (by positivity : (0 : ℝ) < 3 ^ s)]
  calc
    _ = π * 3 ^ j * (2 ^ m * |(a : ℝ)| / 3 ^ s) := by ring
    _ ≤ (22 / 7) * 3 ^ j * (1 / 2 ^ k) := by gcongr
    _ = _ := by ring

theorem half_phase {m : ℕ} (s j : ℕ) {a : ℤ} (ha : Odd a) {v : BWord}
    (hv : v.length = m) :
    fxChar s (-((3 : ResidueGroup s) ^ j * (a : ResidueGroup s) * num v * 2⁻¹)) =
      signedPhase (coefficient s m j a) v := by
  have hodd : Odd (-(3 ^ j * a)) := ((show Odd (3 : ℤ) from ⟨1, rfl⟩).pow.mul ha).neg
  have h := angle_phase s hodd (num v)
  have he : π * ((-(3 ^ j * a) : ℤ) : ℝ) * num v / 3 ^ s =
      coefficient s m j a * (boff v : ℝ) := by
    rw [num_eq_boff, hv, coefficient]
    push_cast
    ring
  rw [Int.cast_neg, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, neg_mul, neg_mul, he] at h
  exact h

/-- The packet after the prefix, in the original residue group. -/
theorem packet_phase {s m k : ℕ} (hm : 0 < m) {x : ResidueGroup s} {a : ℤ}
    (hx : x = 2 ^ (k + m - 1) * (a : ResidueGroup s)) (ha : Odd a) (j l : ℕ) :
    packet s m l (3 ^ j * (x * ((2 : ResidueGroup s)⁻¹) ^ k)) =
      ∑ v ∈ part m l, signedPhase (coefficient s m j a) v := by
  have hc : (2 : ResidueGroup s) ^ (k + m - 1) * 2⁻¹ ^ (k + m) = 2⁻¹ := by
    rw [show ((2 : ResidueGroup s)⁻¹) ^ (k + m) = 2⁻¹ ^ (k + m - 1) * 2⁻¹ by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)], ← mul_assoc, two_pow_mul_inv_two_pow,
      one_mul]
  rw [packet, hx]
  apply sum_congr rfl
  intro v hv
  refine Eq.trans ?_ (half_phase s j ha (mem_allWords.mp (mem_filter.mp hv).1))
  apply congrArg (fun y => fxChar s (-y))
  calc
    _ = 3 ^ j * (a : ResidueGroup s) * num v *
        (2 ^ (k + m - 1) * ((2 : ResidueGroup s)⁻¹) ^ (k + m)) := by
      rw [pow_add _ k m]
      ring
    _ = _ := by rw [hc]

/-- Conditional cost (5). The variable d counts the digits before the suffix. -/
theorem packet_le {s m k : ℕ} (hm : 0 < m) {x : ResidueGroup s} {a : ℤ}
    (hx : x = 2 ^ (k + m - 1) * (a : ResidueGroup s)) (ha : Odd a)
    (hb : 2 ^ (k + m) * |a| ≤ (3 : ℤ) ^ s) (j d : ℕ) :
    (∑ l ∈ range (m + 1), t ^ (j + l) *
      (if 4 ≤ d - l then ‖packet s m l (3 ^ j * (x * ((2 : ResidueGroup s)⁻¹) ^ k))‖
        else (m.choose l : ℝ) * R (d - l))) / 2 ^ m ≤
      t ^ j * (A m d + B m * 3 ^ j / 2 ^ k) :=
  phase_le (g := fun l => packet s m l (3 ^ j * (x * ((2 : ResidueGroup s)⁻¹) ^ k)))
    (d := d) hm (coefficient_le hb j) (fun l _ _ => packet_phase hm hx ha j l)

end CollatzLocal.Five.Swap
end
