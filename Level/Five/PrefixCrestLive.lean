module

public import Level.Five.PrefixCrestMean
public import Level.Five.PrefixCrestPhase
public import Level.Five.KrawErrorFixed

/-!
# Retaining complete count classes

On the retained counts the remaining marked expectation is a function
of the total count alone. Keep that complex expectation inside the
oscillating sum. Use an absolute upper bound on the other counts, where
the final one may already have occurred before the prescribed cut.
-/

@[expose] public section
namespace CollatzLocal.Five.Marked
open Finset CollatzPosDens CollatzPosDens.Level.FixedTime

/-- The continuation carries the scale of the comparison. -/
noncomputable def scaled (s n : ℕ) (x : ResidueGroup s) (f : ℕ → ℂ) (P : ℝ) (j : ℕ) : ℂ :=
  (P : ℂ) * continuation s n j x f

theorem norm_scaled {s j : ℕ} (hj : j < s) (n : ℕ) (x : ResidueGroup s)
    (f : ℕ → ℂ) {P : ℝ} (hP : 0 ≤ P) :
    ‖scaled s n x f P j‖ = P * price s n j x f := by
  rw [scaled, norm_mul, Complex.norm_real, Real.norm_of_nonneg hP, price, ite_eq_left hj]

theorem branch_after {s i M : ℕ} (k : ℕ) (x : ResidueGroup s) (f : ℕ → ℂ)
    {v : BWord} (hv : v.length = M) (h : i + ones v < s) :
    branch s (s - i) (3 ^ i * (x * ((2 : ResidueGroup s)⁻¹) ^ k)) (shift k f) v =
      prefixPhase s M (3 ^ i * (x * ((2 : ResidueGroup s)⁻¹) ^ k)) v *
        continuation s (k + M) (i + ones v) x f := by
  rw [branch_lt _ _ (by omega : ones v < s - i), hv, Nat.sub_sub, shift_shift,
    prefixPhase, continuation]
  rw [show 3 ^ ones v * (3 ^ i * (x * 2⁻¹ ^ k) * 2⁻¹ ^ M) =
    3 ^ (i + ones v) * (x * 2⁻¹ ^ (k + M)) by rw [pow_add, pow_add]; ring]

theorem branch_after_le {s M : ℕ} (k i : ℕ) (x : ResidueGroup s)
    {f : ℕ → ℂ} (hf : Bounded f) {v : BWord} (hv : v.length = M) :
    ‖branch s (s - i) (3 ^ i * (x * ((2 : ResidueGroup s)⁻¹) ^ k)) (shift k f) v‖ ≤
      price s (k + M) (i + ones v) x f := by
  rw [price]
  split
  · next h => rw [branch_after k x f hv h, norm_mul, norm_prefixPhase, one_mul]
  · exact (hf.shift k).norm_branch_le_one ..

/-- A cut after an arbitrary prefix. The retained set indexes suffix counts. -/
theorem retained_suffix {s u r k M : ℕ} (hn : k + M = u + (r + 1)) (hM : r + 1 ≤ M)
    {x : ResidueGroup s} {a : ℤ} (hx : x = 2 ^ u * (a : ResidueGroup s))
    {f : ℕ → ℂ} (hf : Bounded f) {P : ℝ} (hP : 0 ≤ P) {w : BWord} (hw : w.length = k)
    {T : Set ℕ} (hT : ∀ l, l ≤ M → l ∈ T → ones w + l < s)
    (off : ℕ → ℝ) (hoff : ∀ l, l ≤ M → 0 ≤ off l)
    (hbad : ∀ l, l ≤ M → l ∉ T → P * price s (k + M) (ones w + l) x f ≤ off l) :
    P * ‖continuation s k (ones w) x f‖ ≤
      ‖Kraw.fullSuffix M r (freq s (r + 1) a * 3 ^ ones w) (angle s u a) w
        (T.indicator fun l => scaled s (k + M) x f P (ones w + l))‖ + avg M off := by
  rw [continuation, Kraw.fullSuffix]
  refine core_estimate _ (hf.shift k) hP (norm_prefixPhase s k x w) _ _ ?_
  intro v hv
  have hv' := mem_allWords.mp hv
  have hl := (ones_le_length v).trans_eq hv'
  by_cases hlive : ones v ∈ T
  · rw [Set.indicator_of_mem hlive, branch_after k x f hv' (hT _ hl hlive),
      ← prefixPhase_split hn hM hx hw hv', scaled]
    rw [show ∀ a b c d : ℂ, a * b * (c * d) - a * c * (b * d) = 0 by intros; ring,
      norm_zero]
    exact hoff _ hl
  · rw [Set.indicator_of_notMem hlive, mul_zero, sub_zero, norm_mul, norm_mul,
      norm_prefixPhase, Complex.norm_real, Real.norm_of_nonneg hP, one_mul]
    exact (mul_le_mul_of_nonneg_left (branch_after_le k (ones w) x hf hv') hP).trans
      (hbad _ hl hlive)

/-- On the whole word the retained set indexes the final count. -/
theorem retained_block {s u r n : ℕ} (hn : n = u + (r + 1))
    {x : ResidueGroup s} {a : ℤ} (hx : x = 2 ^ u * (a : ResidueGroup s))
    {f : ℕ → ℂ} (hf : Bounded f) {P : ℝ} (hP : 0 ≤ P)
    {T : Set ℕ} (hT : ∀ j, j ≤ n → j ∈ T → j < s)
    (off : ℕ → ℝ) (hoff : ∀ j, j ≤ n → 0 ≤ off j)
    (hbad : ∀ j, j ≤ n → j ∉ T → P * price s n j x f ≤ off j) :
    P * ‖dft s x f‖ ≤
      ‖Kraw.block n r (freq s (r + 1) a) (Swap.rotation (angle s u a))
        (T.indicator (scaled s n x f P))‖ + avg n off := by
  have h := retained_suffix (T := T) (w := []) (k := 0) (M := n) (r := r)
    (by omega : 0 + n = u + (r + 1)) (by omega) hx hf hP rfl
    (by simpa using hT) off hoff (by simpa using hbad)
  simpa [Kraw.fullSuffix, Kraw.block, continuation, dft] using h

end CollatzLocal.Five.Marked
end
