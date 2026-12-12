module

public import Level.Five.KrawErrorFixed

/-!
# The real rotation in the weighted count inequality

For the original phase, the cost of each member of the exponential
envelope is linear in its coefficient. The count bound still uses
the square root of the sum of the squared contributions.
-/

@[expose] public section
namespace CollatzLocal.Five.Kraw
open Finset CollatzPosDens.Level.FixedTime CrestCount
open Swap (rotation norm_rotation)

/-- Equation (10) with an arbitrary mark bounded by a single exponential. -/
theorem errorCost_le {k M : ℕ} {a z : ℝ} (ha : |a| ≤ 22 / 7)
    (hz : 0 ≤ z) (ht : z ≤ 41 / 40) {f : ℕ → ℂ} (hf : ∀ n, n ≤ k + M → ‖f n‖ ≤ z ^ n) :
    errorCost k M (rotation a) (rotation a) f ≤ 30 * 0.9692 ^ k * Z z ^ (k + M) := by
  refine le_trans ?_ (phaseCharge_le k M ha hz ht)
  rw [errorCost, phaseCharge]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun v hv =>
    mul_le_mul_of_nonneg_left (hf _ (mem_range_succ_iff.mp (ones_mem hv))) (norm_nonneg _))
    (by positivity)

/-- Each count can choose a different member of the exponential envelope. -/
theorem errorCost_max_le {k M : ℕ} {a : ℝ} (ha : |a| ≤ 22 / 7)
    {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (c z : ι → ℝ)
    (hc : ∀ i ∈ s, 0 ≤ c i) (hz : ∀ i ∈ s, 0 ≤ z i) (ht : ∀ i ∈ s, z i ≤ 41 / 40)
    {f : ℕ → ℂ} (hf : ∀ n, n ≤ k + M → ‖f n‖ ≤ s.sup' hs (fun i => c i * z i ^ n)) :
    errorCost k M (rotation a) (rotation a) f ≤
      ∑ i ∈ s, 30 * 0.9692 ^ k * c i * Z (z i) ^ (k + M) := by
  calc
    _ ≤ ((2 : ℝ) ^ (k + M))⁻¹ * ∑ v ∈ allWords (k + M),
          ‖rotation a v - rotation a (v.take k)‖ * ∑ i ∈ s, c i * z i ^ ones v := by
      unfold errorCost
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun v hv =>
        mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) (by positivity)
      obtain ⟨i, hi, he⟩ := (le_sup'_iff hs).mp (hf _ (mem_range_succ_iff.mp (ones_mem hv)))
      exact he.trans (single_le_sum (f := fun j => c j * z j ^ ones v)
        (fun j hj => mul_nonneg (hc j hj) (pow_nonneg (hz j hj) _)) hi)
    _ = ∑ i ∈ s, c i * phaseCharge k M a (z i) := by
      simp only [phaseCharge, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => sum_congr rfl fun v _ => ?_
      ring
    _ ≤ _ := by
      refine sum_le_sum fun i hi => ?_
      refine (mul_le_mul_of_nonneg_left
        (phaseCharge_le k M ha (hz i hi) (ht i hi)) (hc i hi)).trans_eq ?_
      ring

/-- Equations (7) and (10) for the original phase on all k + M bits. -/
theorem block_rotation_le {k M r : ℕ} (hM : 63 ≤ M) (hr : 2 ≤ r) (hp : M < 2 ^ (r - 1))
    (hR : 3 * r < 2 * M - 3) {b : ZMod (2 ^ (r + 1))} (hb : IsUnit b)
    {a : ℝ} (ha : |a| ≤ 22 / 7) {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (c z : ι → ℝ)
    (hc : ∀ i ∈ s, 0 ≤ c i) (hz : ∀ i ∈ s, 1 ≤ z i) (ht : ∀ i ∈ s, z i ≤ 41 / 40)
    {f : ℕ → ℂ} (hf : ∀ n, n ≤ k + M → ‖f n‖ ≤ s.sup' hs (fun i => c i * z i ^ n)) :
    ‖block (k + M) r b (rotation a) f‖ ≤
      L M (r + 1) * Real.sqrt (∑ i ∈ s, c i ^ 2 * S (z i) ^ k * Tilt.J (z i) ^ M) +
        ∑ i ∈ s, 30 * 0.9692 ^ k * c i * Z (z i) ^ (k + M) := by
  refine (block_with_error hM hr hp hR hb (rotation a) (χ := rotation a)
    (fun w _ => (norm_rotation a w).le) hs c z hz hf).trans (add_le_add le_rfl ?_)
  exact errorCost_max_le ha hs c z hc (fun i hi => zero_le_one.trans (hz i hi)) ht hf

/-- The retained set is arbitrary and the hypotheses on the mark are needed only there. -/
theorem block_rotation_retained {k M r : ℕ} (hM : 63 ≤ M) (hr : 2 ≤ r) (hp : M < 2 ^ (r - 1))
    (hR : 3 * r < 2 * M - 3) {b : ZMod (2 ^ (r + 1))} (hb : IsUnit b)
    {a : ℝ} (ha : |a| ≤ 22 / 7) {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (c z : ι → ℝ)
    (hc : ∀ i ∈ s, 0 ≤ c i) (hz : ∀ i ∈ s, 1 ≤ z i) (ht : ∀ i ∈ s, z i ≤ 41 / 40)
    {T : Set ℕ} {f : ℕ → ℂ}
    (hf : ∀ n, n ≤ k + M → n ∈ T → ‖f n‖ ≤ s.sup' hs (fun i => c i * z i ^ n)) :
    ‖block (k + M) r b (rotation a) (T.indicator f)‖ ≤
      L M (r + 1) * Real.sqrt (∑ i ∈ s, c i ^ 2 * S (z i) ^ k * Tilt.J (z i) ^ M) +
        ∑ i ∈ s, 30 * 0.9692 ^ k * c i * Z (z i) ^ (k + M) := by
  refine block_rotation_le hM hr hp hR hb ha hs c z hc hz ht (indicator_bound ?_ hf)
  intro n _
  apply (le_sup'_iff hs).mpr
  obtain ⟨i, hi⟩ := hs
  exact ⟨i, hi, mul_nonneg (hc i hi) (pow_nonneg (zero_le_one.trans (hz i hi)) _)⟩

/-- The unit weight used beyond the last finite range of skips. -/
theorem block_rotation_one {k M r : ℕ} (hM : 63 ≤ M) (hr : 2 ≤ r) (hp : M < 2 ^ (r - 1))
    (hR : 3 * r < 2 * M - 3) {b : ZMod (2 ^ (r + 1))} (hb : IsUnit b)
    {a : ℝ} (ha : |a| ≤ 22 / 7) {f : ℕ → ℂ} (hf : ∀ n, n ≤ k + M → ‖f n‖ ≤ 1) :
    ‖block (k + M) r b (rotation a) f‖ ≤ L M (r + 1) + 30 * 0.9692 ^ k := by
  have h := block_rotation_le (k := k) hM hr hp hR hb ha (s := {(0 : ℕ)})
    (singleton_nonempty _) (fun _ => 1) (fun _ => 1) (fun _ _ => zero_le_one)
    (fun _ _ => le_rfl) (fun _ _ => by norm_num) (f := f) (fun n hn => by simpa using hf n hn)
  simpa [show S 1 = 1 by norm_num [S], show Tilt.J 1 = 1 by norm_num [Tilt.J],
    show Z 1 = 1 by norm_num [Z]] using h

end CollatzLocal.Five.Kraw
end
