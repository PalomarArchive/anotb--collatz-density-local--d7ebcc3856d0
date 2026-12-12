module

public import Level.Five.PrefixMarkLaw
import CollatzPosDens.Seed.S05PrefixResidue

/-!
# Conditioning on the first letter or the first bit

A first wait of length `a` translates the mark by `a`. Isolating the
term at one and reindexing longer waits gives the binary recursion.
-/

@[expose] public section
namespace CollatzLocal.Five.Marked
open CollatzPosDens

/-- Contribution of a first letter of length `a`, including its probability. -/
noncomputable def letter (s d : ℕ) (x : ResidueGroup s) (f : ℕ → ℂ) (a : ℕ) : ℂ :=
  ((2 : ℂ) ^ a)⁻¹ * fxChar s (-(x * ((2 : ResidueGroup s)⁻¹) ^ a)) *
    core s d (3 * (x * ((2 : ResidueGroup s)⁻¹) ^ a)) (shift a f)

private theorem term_cons (s : ℕ) (x : ResidueGroup s) (f : ℕ → ℂ) (a : ℕ+) (w : Word) :
    term s x f (a :: w) =
      ((2 : ℂ) ^ (a : ℕ))⁻¹ * fxChar s (-(x * ((2 : ResidueGroup s)⁻¹) ^ (a : ℕ))) *
        term s (3 * (x * ((2 : ResidueGroup s)⁻¹) ^ (a : ℕ))) (shift a f) w := by
  have he (z : ResidueGroup s) :
      -(2⁻¹ ^ (a : ℕ) * (1 + 3 * z) * x) =
        -(x * 2⁻¹ ^ (a : ℕ)) + -(z * (3 * (x * 2⁻¹ ^ (a : ℕ)))) := by ring
  rw [term, term, Word.valSum_cons, pow_add, mul_inv_rev, dyadicRed_off_cons,
    he, AddChar.map_add_eq_mul, shift]
  ring

/-- The exact first-letter law, including convergence of the outer series. -/
theorem first_letter (s d : ℕ) (x : ResidueGroup s) {f : ℕ → ℂ} (hf : Bounded f) :
    HasSum (fun n : ℕ => letter s d x f (n + 1)) (core s (d + 1) x f) := by
  rw [← hasSum_pnat_iff_hasSum_succ (f := letter s d x f)]
  have hT := (hf.summable_norm s (d + 1) x).of_norm
  rw [← (Word.consLengthEquiv d).summable_iff] at hT
  rw [core, ← (Word.consLengthEquiv d).tsum_eq]
  refine hT.hasSum.prod_fiberwise fun a => ?_
  change HasSum (fun w : {w : Word | w.length = d} => term s x f (a :: (w : Word))) _
  simp_rw [term_cons]
  exact ((hf.shift a).summable_norm s d (3 * (x * 2⁻¹ ^ (a : ℕ)))).of_norm.hasSum.mul_left _

private theorem letter_succ (s d : ℕ) (x : ResidueGroup s) (f : ℕ → ℂ) (n : ℕ) :
    2 * letter s d x f (n + 1) = letter s d (x * 2⁻¹) (shift 1 f) n := by
  have hp : x * 2⁻¹ ^ (n + 1) = x * 2⁻¹ * 2⁻¹ ^ n := by rw [pow_succ', mul_assoc]
  rw [letter, letter, hp, shift_shift, Nat.add_comm 1 n, pow_succ (2 : ℂ), mul_inv_rev,
    ← mul_assoc, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_mul]

/-- Reading the next bit advances the mark in both branches. Only a one consumes a letter. -/
theorem cut_step (s d : ℕ) (x : ResidueGroup s) {f : ℕ → ℂ} (hf : Bounded f) :
    2 * core s (d + 1) x f = core s (d + 1) (x * 2⁻¹) (shift 1 f) +
      fxChar s (-(x * 2⁻¹)) * core s d (3 * (x * 2⁻¹)) (shift 1 f) := by
  have h := first_letter s d x hf
  rw [← h.tsum_eq, h.summable.tsum_eq_zero_add, mul_add, add_comm,
    ← (first_letter s d (x * 2⁻¹) (hf.shift 1)).tsum_eq, ← tsum_mul_left]
  congr 1
  · exact tsum_congr fun n => letter_succ s d x f (n + 1)
  · rw [letter_succ, letter, shift_zero, pow_zero, pow_zero, inv_one, one_mul, mul_one]

/-- Conditioning on the first letter propagates a uniform marked estimate to the next depth. -/
theorem Bound.succ {d : ℕ} {C : ℝ} (h : Bound d C) : Bound (d + 1) C := by
  intro x hx f hf
  have hs := first_letter (d + 1) d x hf
  have ht := hasSum_geometric_two' C
  rw [dft, ← hs.tsum_eq]
  refine (norm_tsum_le_tsum_norm hs.summable.norm).trans
    ((hs.summable.norm.tsum_le_tsum ?_ ht.summable).trans_eq ht.tsum_eq)
  intro n
  rw [letter, norm_mul, norm_mul, AddChar.norm_apply, mul_one, norm_inv, norm_pow,
    Complex.norm_ofNat]
  have hc : ‖core (d + 1) d (3 * (x * 2⁻¹ ^ (n + 1))) (shift (n + 1) f)‖ ≤ C := by
    rw [← pow_one (3 : ResidueGroup (d + 1)), core_reduce]
    exact h _ ((unit_shift hx _).map _) _ (hf.shift _)
  refine (mul_le_mul_of_nonneg_left hc (by positivity : (0 : ℝ) ≤ (2 ^ (n + 1))⁻¹)).trans_eq ?_
  rw [pow_succ, mul_inv_rev]
  ring

theorem Bound.mono {d s : ℕ} {C : ℝ} (h : Bound d C) (hds : d ≤ s) : Bound s C := by
  induction s, hds using Nat.le_induction with
  | base => exact h
  | succ _ _ ih => exact ih.succ

end CollatzLocal.Five.Marked
end
