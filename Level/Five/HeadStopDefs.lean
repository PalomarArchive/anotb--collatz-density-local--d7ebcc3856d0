module

public import Level.FixedTime.Transfer

/-!
# Binary heads below a multiplier barrier

The test includes the empty prefix and the whole word. A head that
touches the barrier fails the test, even if it later falls below it.
-/

@[expose] public section
namespace CollatzLocal.Five

open Finset CollatzPosDens.Level.FixedTime

/-- All prefix multipliers stay strictly below the barrier. -/
def HeadSafe (B : ℝ) (w : BWord) : Prop :=
  ∀ u : BWord, u <+: w → (bwt u : ℝ) < B

open Classical in
/-- The length-H heads passing the multiplier test. -/
noncomputable def safeHeads (B : ℝ) (H : ℕ) : Finset BWord :=
  (allWords H).filter (HeadSafe B)

theorem mem_safeHeads {B : ℝ} {H : ℕ} {w : BWord} :
    w ∈ safeHeads B H ↔ w.length = H ∧ HeadSafe B w := by
  classical
  rw [safeHeads, mem_filter, mem_allWords]

theorem headSafe_nil {B : ℝ} : HeadSafe B [] ↔ 1 < B := by
  simp [HeadSafe]

theorem HeadSafe.prefix {B : ℝ} {u w : BWord} (h : HeadSafe B w) (hp : u <+: w) :
    HeadSafe B u := fun v hv => h v (hv.trans hp)

theorem HeadSafe.weight_lt {B : ℝ} {w : BWord} (h : HeadSafe B w) : (bwt w : ℝ) < B :=
  h w List.prefix_rfl

theorem headSafe_snoc {B : ℝ} {w : BWord} {a : Bool} :
    HeadSafe B (w ++ [a]) ↔ HeadSafe B w ∧ (bwt (w ++ [a]) : ℝ) < B := by
  refine ⟨fun h => ⟨h.prefix (List.prefix_append _ _), h.weight_lt⟩, ?_⟩
  rintro ⟨h, ha⟩ u hu
  rcases List.prefix_or_prefix_of_prefix hu (List.prefix_append w [a]) with hp | hp
  · exact h u hp
  by_cases he : w.length = u.length
  · rw [← hp.eq_of_length he]
    exact h.weight_lt
  have h₁ := hp.length_le
  have h₂ := hu.length_le
  have he' : u.length = (w ++ [a]).length := by
    simp only [List.length_append, List.length_singleton] at h₂ ⊢
    omega
  rw [hu.eq_of_length he']
  exact ha

end CollatzLocal.Five
end
