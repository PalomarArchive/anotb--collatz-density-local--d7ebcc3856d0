module

public import Level.Five.KrawPhase
public import Level.Five.CrestCount

/-!
# Weighted norms of the count masses

Apply Cauchy–Schwarz on pairs consisting of a prefix word and a suffix
count. One squared factor is bounded by the energy on a single orbit.
The other averages the squared continuation cost over the fair prefix.
-/

@[expose] public section
namespace CollatzLocal.Five.Kraw
open Finset CollatzPosDens.Level.FixedTime CrestCount

/-- Total cost at a fixed prefix, retaining the suffix count. -/
noncomputable def cost (M r : ℕ) (b : ZMod (2 ^ (r + 1))) (W : ℕ → ℝ) : ℝ :=
  ∑ l ∈ range (M + 1), ‖countMass M r l b‖ * |W l|

/-- Average cost for a weight on the total number of ones. -/
noncomputable def meanCost (k M r : ℕ) (B : BWord → ZMod (2 ^ (r + 1))) (W : ℕ → ℝ) : ℝ :=
  ((2 : ℝ) ^ k)⁻¹ * ∑ w ∈ allWords k, cost M r (B w) (fun l => W (ones w + l))

private theorem one_count {M r : ℕ} (hM : r + 1 ≤ M) (l : ℕ)
    {b : ZMod (2 ^ (r + 1))} (hb : IsUnit b) (t : ℝ) :
    ‖countMass M r l b‖ * |t| ≤
      ∑ i ∈ range (r + 1), (2 : ℝ)⁻¹ * (‖U r i (b * 3 ^ l)‖ * (|Tilt.D M (i + 1) l| * |t|)) := by
  rw [countMass_eq hM l hb, norm_mul, norm_inv, Complex.norm_ofNat]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity : (0 : ℝ) ≤ 2⁻¹))
    (abs_nonneg _)).trans_eq ?_
  rw [mul_sum, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  ring

private noncomputable def amp (r i : ℕ) (B : BWord → ZMod (2 ^ (r + 1)))
    (p : BWord × ℕ) : ℝ := ‖U r i (B p.1 * 3 ^ p.2)‖

private noncomputable def price (M i : ℕ) (W : ℕ → ℝ) (p : BWord × ℕ) : ℝ :=
  |Tilt.D M (i + 1) p.2| * |W (ones p.1 + p.2)|

private theorem amp_sq {k M r : ℕ} (hr : 2 ≤ r) (hp : M < 2 ^ (r - 1))
    {B : BWord → ZMod (2 ^ (r + 1))} (hB : ∀ w ∈ allWords k, IsUnit (B w)) (i : ℕ) :
    ∑ p ∈ allWords k ×ˢ range (M + 1), amp r i B p ^ 2 ≤
      (2 : ℝ) ^ k * ((r.choose i : ℝ) / 2) := by
  rw [sum_product]
  calc
    _ ≤ ∑ _w ∈ allWords k, (r.choose i : ℝ) / 2 :=
      sum_le_sum fun w hw => sum_U_sq hr hp (hB w hw) i
    _ = _ := by rw [sum_const, nsmul_eq_mul, card_allWords, Nat.cast_pow, Nat.cast_ofNat]

private theorem prefix_sq (k l : ℕ) (W : ℕ → ℝ) :
    ∑ w ∈ allWords k, W (ones w + l) ^ 2 = (2 : ℝ) ^ k * prefixSq k W l := by
  rw [sum_words_count k (fun j => W (j + l) ^ 2), prefixSq, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [← mul_assoc, mul_div_cancel₀ _ (by positivity)]

private theorem price_sq (k M i : ℕ) (W : ℕ → ℝ) :
    ∑ p ∈ allWords k ×ˢ range (M + 1), price M i W p ^ 2 =
      (2 : ℝ) ^ k * ∑ l ∈ range (M + 1), Tilt.D M (i + 1) l ^ 2 * prefixSq k W l := by
  rw [sum_product, sum_comm, mul_sum]
  refine sum_congr rfl fun l _ => ?_
  simp only [price, mul_pow, sq_abs]
  rw [← mul_sum, prefix_sq, mul_left_comm]

private theorem cauchy {ι : Type*} {s : Finset ι} {f g : ι → ℝ} {N c d : ℝ} (hN : 0 < N)
    (hf : ∑ p ∈ s, f p ^ 2 ≤ N * (c / 2)) (hg : ∑ p ∈ s, g p ^ 2 = N * d) :
    N⁻¹ * (2 : ℝ)⁻¹ * ∑ p ∈ s, f p * g p ≤ Real.sqrt (c / 8 * d) := by
  have h := (sum_mul_sq_le_sq_mul_sq s f g).trans
    (mul_le_mul_of_nonneg_right hf (sum_nonneg fun _ _ => sq_nonneg _))
  rw [hg] at h
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans_eq ?_
  field_simp
  ring

/-- The count inequality before specifying an exponential majorant. -/
theorem meanCost_cauchy {k M r : ℕ} (hM : r + 1 ≤ M) (hr : 2 ≤ r) (hp : M < 2 ^ (r - 1))
    {B : BWord → ZMod (2 ^ (r + 1))} (hB : ∀ w ∈ allWords k, IsUnit (B w)) (W : ℕ → ℝ) :
    meanCost k M r B W ≤
      ∑ i ∈ range (r + 1), Real.sqrt ((r.choose i : ℝ) / 8 *
        ∑ l ∈ range (M + 1), Tilt.D M (i + 1) l ^ 2 * prefixSq k W l) := by
  calc
    _ ≤ ((2 : ℝ) ^ k)⁻¹ * ∑ p ∈ allWords k ×ˢ range (M + 1),
          ∑ i ∈ range (r + 1), (2 : ℝ)⁻¹ * (amp r i B p * price M i W p) := by
      rw [meanCost, sum_product]
      exact mul_le_mul_of_nonneg_left (sum_le_sum fun w hw =>
        sum_le_sum fun l _ => one_count hM l (hB w hw) (W (ones w + l))) (by positivity)
    _ = ∑ i ∈ range (r + 1), ((2 : ℝ) ^ k)⁻¹ * 2⁻¹ *
          ∑ p ∈ allWords k ×ˢ range (M + 1), amp r i B p * price M i W p := by
      rw [sum_comm, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [← mul_sum, mul_assoc]
    _ ≤ _ := sum_le_sum fun i _ =>
      cauchy (by positivity) (amp_sq hr hp hB i) (price_sq k M i W)

/-- Equation (7) for arbitrary unit frequencies and a finite maximum of exponentials. -/
theorem meanCost_le {k M r : ℕ} (hM : 63 ≤ M) (hr : 2 ≤ r) (hp : M < 2 ^ (r - 1))
    (hR : 3 * r < 2 * M - 3) {B : BWord → ZMod (2 ^ (r + 1))}
    (hB : ∀ w ∈ allWords k, IsUnit (B w))
    {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (a z : ι → ℝ) (hz : ∀ x ∈ s, 1 ≤ z x)
    {W : ℕ → ℝ} (hW : ∀ n, n ≤ k + M → |W n| ≤ s.sup' hs (fun x => a x * z x ^ n)) :
    meanCost k M r B W ≤
      L M (r + 1) * Real.sqrt (∑ x ∈ s, a x ^ 2 * S (z x) ^ k * Tilt.J (z x) ^ M) :=
  (meanCost_cauchy (by omega : r + 1 ≤ M) hr hp hB W).trans (max_count_le hM hR hs a z hz hW)

/-- A single exponential at a fixed prefix, before its initial factor z^j. -/
theorem cost_single {M r : ℕ} (hM : 63 ≤ M) (hr : 2 ≤ r) (hp : M < 2 ^ (r - 1))
    (hR : 3 * r < 2 * M - 3) {b : ZMod (2 ^ (r + 1))} (hb : IsUnit b) {z : ℝ} (hz : 1 ≤ z) :
    cost M r b (fun l => z ^ l) ≤ L M (r + 1) * Real.sqrt (Tilt.J z ^ M) := by
  have hz' : 0 ≤ z := zero_le_one.trans hz
  have h := meanCost_le (k := 0) hM hr hp hR (B := fun _ => b) (fun _ _ => hb)
    (s := {(0 : ℕ)}) (singleton_nonempty _) (fun _ => 1) (fun _ => z) (fun _ _ => hz)
    (W := fun n => z ^ n) (fun n _ => by simp [abs_of_nonneg (pow_nonneg hz' n)])
  simpa [meanCost, allWords] using h

theorem cost_shift {M r : ℕ} (hM : 63 ≤ M) (hr : 2 ≤ r) (hp : M < 2 ^ (r - 1))
    (hR : 3 * r < 2 * M - 3) {b : ZMod (2 ^ (r + 1))} (hb : IsUnit b) {z : ℝ} (hz : 1 ≤ z)
    (j : ℕ) :
    cost M r b (fun l => z ^ (j + l)) ≤ z ^ j * (L M (r + 1) * Real.sqrt (Tilt.J z ^ M)) := by
  have hz' : 0 ≤ z := zero_le_one.trans hz
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (cost_single hM hr hp hR hb hz) (pow_nonneg hz' j))
  rw [cost, cost, mul_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [pow_add, abs_mul, abs_of_nonneg (pow_nonneg hz' j), mul_left_comm]

end CollatzLocal.Five.Kraw
end
