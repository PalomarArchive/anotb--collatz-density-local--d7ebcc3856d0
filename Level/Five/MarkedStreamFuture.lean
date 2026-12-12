module

public import Level.Five.MarkedStream

/-!
# Tests of the stopping time and later bits

Once the required count has been reached, future bits affect only the
test. Averaging those bits separately for each possible stopping time
produces a single mark on the geometric total.
-/

@[expose] public section
namespace CollatzLocal.Five.Marked
open Finset CollatzPosDens CollatzPosDens.Level.FixedTime

/-- Sum over all stopped paths with a test on the total and the unused bits. -/
noncomputable def futureSum {s : ℕ} (d L : ℕ) (x : ResidueGroup s)
    (g : ℕ → BWord → ℂ) : ℂ :=
  ∑ w ∈ allWords L with d ≤ ones w,
    fxChar s (-(headResidue s w * x)) * g (stop d w) (w.drop (stop d w))

noncomputable def futureMean (L : ℕ) (g : ℕ → BWord → ℂ) (n : ℕ) : ℂ :=
  ((2 : ℂ) ^ (L - n))⁻¹ * ∑ v ∈ allWords (L - n), g n v

private theorem futureSum_step {s : ℕ} (d L : ℕ) (x : ResidueGroup s)
    (g : ℕ → BWord → ℂ) :
    futureSum (d + 1) (L + 1) x g =
      futureSum (d + 1) L (x * 2⁻¹) (fun n => g (1 + n)) +
      fxChar s (-(x * 2⁻¹)) * futureSum d L (3 * (x * 2⁻¹)) (fun n => g (1 + n)) := by
  unfold futureSum
  rw [sum_filter, Kraw.sum_words_cons, sum_filter, sum_filter, mul_sum]
  refine congrArg₂ (· + ·) (sum_congr rfl ?_) (sum_congr rfl ?_)
  · intro w _
    have he : 2⁻¹ * headResidue s w * x = headResidue s w * (x * 2⁻¹) := by ring
    simp [ones, stop, headResidue_false, he, Nat.one_add]
  · intro w _
    have he : -((2⁻¹ + 3 * 2⁻¹ * headResidue s w) * x) =
        -(x * 2⁻¹) + -(headResidue s w * (3 * (x * 2⁻¹))) := by ring
    rw [headResidue_true, he, AddChar.map_add_eq_mul]
    simp [ones, stop, Nat.one_add, mul_assoc, mul_ite]

/-- Only the sum of the test over the remaining bits matters at each total. -/
theorem futureSum_congr {s d L : ℕ} (x : ResidueGroup s) (hx : 3 ^ d * x = 0)
    {g g' : ℕ → BWord → ℂ}
    (he : ∀ n ≤ L, ∑ v ∈ allWords (L - n), g n v = ∑ v ∈ allWords (L - n), g' n v) :
    futureSum d L x g = futureSum d L x g' := by
  induction L generalizing d x g g' with
  | zero =>
    cases d with
    | zero =>
      have hz : x = 0 := by simpa using hx
      simpa [futureSum, hz, stop] using he 0 (Nat.zero_le _)
    | succ d => simp [futureSum, allWords, sum_filter]
  | succ L ih =>
    cases d with
    | zero =>
      have hz : x = 0 := by simpa using hx
      simpa [futureSum, hz, stop] using he 0 (Nat.zero_le _)
    | succ d =>
      have hf : 3 ^ (d + 1) * (x * 2⁻¹) = 0 := by rw [← mul_assoc, hx, zero_mul]
      have ht : 3 ^ d * (3 * (x * 2⁻¹)) = 0 := by
        rw [← mul_assoc, ← pow_succ, ← mul_assoc, hx, zero_mul]
      have hh : ∀ n ≤ L, ∑ v ∈ allWords (L - n), g (1 + n) v =
          ∑ v ∈ allWords (L - n), g' (1 + n) v := by
        intro n hn
        simpa only [Nat.add_comm 1 n, Nat.add_sub_add_right] using he (1 + n) (by omega)
      rw [futureSum_step, futureSum_step,
        ih _ hf (g := fun n => g (1 + n)) (g' := fun n => g' (1 + n)) hh,
        ih _ ht (g := fun n => g (1 + n)) (g' := fun n => g' (1 + n)) hh]

theorem futureSum_mean {s d L : ℕ} (x : ResidueGroup s) (hx : 3 ^ d * x = 0)
    (g : ℕ → BWord → ℂ) :
    futureSum d L x g = futureSum d L x (fun n _ => futureMean L g n) := by
  refine futureSum_congr x hx fun n _ => ?_
  rw [sum_const, card_allWords, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, futureMean,
    mul_inv_cancel_left₀ (pow_ne_zero _ (by norm_num : (2 : ℂ) ≠ 0))]

theorem futureMean_bounded (L : ℕ) {g : ℕ → BWord → ℂ}
    (hg : ∀ n v, ‖g n v‖ ≤ 1) : Bounded (futureMean L g) := by
  intro n
  rw [futureMean, norm_mul, norm_inv, norm_pow, Complex.norm_ofNat]
  refine le_trans (mul_le_mul_of_nonneg_left
    ((norm_sum_le _ _).trans (sum_le_sum fun v _ => hg n v)) (by positivity)) ?_
  rw [sum_const, card_allWords, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat,
    inv_mul_cancel₀ (by positivity)]

theorem shiftedStream_future_eq {a d : ℕ} (hd : d ≤ a) (H L : ℕ) (ξ : ResidueGroup a)
    {g : ℕ → BWord → ℂ} (hg : Bounded (futureMean L g)) :
    ((2 : ℂ) ^ L)⁻¹ * futureSum (a - d) L (3 ^ d * (ξ * 2⁻¹ ^ H)) g =
      dft (a - d) (residueReduction (Nat.sub_le a d) ξ * 2⁻¹ ^ H)
        (through L (futureMean L g)) := by
  have hx : 3 ^ (a - d) * (3 ^ d * (ξ * 2⁻¹ ^ H)) = 0 := by
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hd, three_pow_self_residueGroup, zero_mul]
  rw [futureSum_mean _ hx]
  exact shiftedStream_mark_eq hd H L ξ hg

theorem shiftedStream_future_sq {a d : ℕ} {ξ : ResidueGroup a} (hs : 1158 ≤ a - d)
    (H L : ℕ) (hξ : IsUnit ξ) {g : ℕ → BWord → ℂ} (hg : Bounded (futureMean L g)) :
    ‖((2 : ℂ) ^ L)⁻¹ * futureSum (a - d) L (3 ^ d * (ξ * 2⁻¹ ^ H)) g‖ ^ 2 ≤
      (0.00001 : ℝ) ^ 2 * (1000 / ((a - d : ℕ) : ℝ)) ^ (5 : ℕ) := by
  rw [shiftedStream_future_eq (by omega) H L ξ hg]
  exact power_bound_sq hs (unit_shift (hξ.map _) H) (hg.through L)

end CollatzLocal.Five.Marked
end
