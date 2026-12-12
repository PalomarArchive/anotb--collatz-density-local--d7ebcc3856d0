module

public import Level.Five.HeadCutVisits
public import Level.Five.MarkedStreamFuture

/-!
# Terminal suffixes as a single test of the remaining total

Fix the count of the head. A suffix is selected by its stopping time
at the conductor and the bits following that time. Conditional on the
stopping time the latter bits are fair. Summing over terminal choices
therefore gives a single mark equal to the sum of their fair masses.
-/

@[expose] public section
namespace CollatzLocal.Five.Marked
open Finset CollatzPosDens CollatzPosDens.Level.FixedTime

variable {ι : Type*} {a d L : ℕ} {R : Finset BWord} {W : ℕ → Finset BWord}

private def futureTest (W : ℕ → Finset BWord) (n : ℕ) (v : BWord) : ℂ :=
  if v ∈ W n then 1 else 0

private theorem futureTest_bound (L : ℕ) (W : ℕ → Finset BWord) :
    Bounded (through L (futureMean L (futureTest W))) := by
  apply Bounded.through
  refine futureMean_bounded _ fun n v => ?_
  unfold futureTest
  split <;> simp

private theorem futureTest_mean (hW : ∀ n ≤ L, W n ⊆ allWords (L - n)) (n : ℕ) :
    through L (futureMean L (futureTest W)) n =
      ((if n ≤ L then bmass (W n) else 0 : ℝ) : ℂ) := by
  by_cases hn : n ≤ L
  · have he : (allWords (L - n)).filter (fun v => v ∈ W n) = W n := by
      ext v
      rw [mem_filter]
      exact ⟨And.right, fun hv => ⟨hW n hn hv, hv⟩⟩
    rw [through, ite_eq_left hn, ite_eq_left hn, futureMean, bmass]
    unfold futureTest
    rw [← sum_filter, he, mul_sum, Complex.ofReal_sum]
    refine sum_congr rfl fun v hv => ?_
    rw [mem_allWords.mp (hW n hn hv), mul_one, Complex.ofReal_inv, Complex.ofReal_pow,
      Complex.ofReal_ofNat]
  · simp [through, hn]

private theorem futureTest_eq (ξ : ResidueGroup a) (d H : ℕ) (hR : R ⊆ allWords L)
    (hmem : ∀ v ∈ allWords L, a - d ≤ ones v →
      (v ∈ R ↔ v.drop (stop (a - d) v) ∈ W (stop (a - d) v))) :
    shiftedFamily a d H L R ξ = ((2 : ℂ) ^ L)⁻¹ *
      futureSum (a - d) L (3 ^ d * (ξ * 2⁻¹ ^ H)) (futureTest W) := by
  rw [shiftedFamily, futureSum]
  refine congrArg₂ (· * ·) rfl ?_
  have he : ((allWords L).filter (fun v => a - d ≤ ones v)).filter (fun v => v ∈ R) =
      R.filter (fun v => a - d ≤ ones v) := by
    ext v
    simp only [mem_filter]
    exact ⟨fun hv => ⟨hv.2, hv.1.2⟩, fun hv => ⟨⟨hR hv.1, hv.2⟩, hv.1⟩⟩
  rw [← he, sum_filter]
  refine sum_congr rfl fun v hv => ?_
  obtain ⟨hv, hd⟩ := mem_filter.mp hv
  simp only [futureTest, mul_ite, mul_one, mul_zero, hmem v hv hd]

theorem dft_finset_sum (s : ℕ) (x : ResidueGroup s) (I : Finset ι)
    (f : ι → ℕ → ℂ) (hf : ∀ i ∈ I, Bounded (f i)) :
    ∑ i ∈ I, dft s x (f i) = dft s x (fun n => ∑ i ∈ I, f i n) := by
  unfold dft core
  rw [← Summable.tsum_finsetSum (fun i hi => ((hf i hi).summable_norm s s x).of_norm)]
  exact tsum_congr fun _ => by simp only [term, mul_sum]

/-- The test is a sum of probabilities, one for each candidate visit. -/
theorem shiftedFamily_sum_eq (hd : d ≤ a) (H : ℕ) (ξ : ResidueGroup a)
    (I : Finset ι) (L : ι → ℕ) (R : ι → Finset BWord) (W : ι → ℕ → Finset BWord)
    (hR : ∀ i ∈ I, R i ⊆ allWords (L i))
    (hW : ∀ i ∈ I, ∀ n ≤ L i, W i n ⊆ allWords (L i - n))
    (hmem : ∀ i ∈ I, ∀ v ∈ allWords (L i), a - d ≤ ones v →
      (v ∈ R i ↔ v.drop (stop (a - d) v) ∈ W i (stop (a - d) v))) :
    ∑ i ∈ I, shiftedFamily a d H (L i) (R i) ξ =
      dft (a - d) (residueReduction (Nat.sub_le a d) ξ * 2⁻¹ ^ H)
        (fun n => ((∑ i ∈ I, if n ≤ L i then bmass (W i n) else 0 : ℝ) : ℂ)) := by
  let f (i : ι) := through (L i) (futureMean (L i) (futureTest (W i)))
  have hf (i : ι) (_hi : i ∈ I) : Bounded (f i) := futureTest_bound _ _
  refine Eq.trans ?_ ((dft_finset_sum (a - d)
    (residueReduction (Nat.sub_le a d) ξ * 2⁻¹ ^ H) I f hf).trans ?_)
  · refine sum_congr rfl fun i hi => ?_
    rw [futureTest_eq ξ d H (hR i hi) (hmem i hi)]
    refine shiftedStream_future_eq hd H (L i) ξ (futureMean_bounded _ ?_)
    intro n v
    unfold futureTest
    split <;> simp
  · refine congrArg (dft _ _) (funext fun n => ?_)
    rw [Complex.ofReal_sum]
    exact sum_congr rfl fun i hi => futureTest_mean (hW i hi) n

end CollatzLocal.Five.Marked
end
