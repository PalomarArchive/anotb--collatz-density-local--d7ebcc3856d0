module

public import Level.Five.ClockLate
public import Level.Five.Family
public import Level.Five.Filters

/-! # Binary words at the terminal visit -/

@[expose] public section
namespace CollatzLocal.Five

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime

noncomputable def visitAt (ℓ : ℝ) (d : ℕ) : Finset BWord :=
  (allWords (lateB ℓ d)).filter (fun w => ones w = d ∧ w.getLast? = some true)

noncomputable def visits (S ℓ : ℝ) : Finset BWord :=
  (Ioc (lateK S) (lateH S ℓ)).biUnion (visitAt ℓ)

variable {ℓ S : ℝ} {d : ℕ} {w : BWord}

theorem mem_visitAt : w ∈ visitAt ℓ d ↔
    w.length = lateB ℓ d ∧ ones w = d ∧ w.getLast? = some true := by
  rw [visitAt, mem_filter, mem_allWords]

theorem mem_visits : w ∈ visits S ℓ ↔
    lateK S < ones w ∧ ones w ≤ lateH S ℓ ∧
      w.length = lateB ℓ (ones w) ∧ w.getLast? = some true := by
  rw [visits, mem_biUnion]
  constructor
  · rintro ⟨d, hd, hw⟩
    obtain ⟨hl, rfl, he⟩ := mem_visitAt.mp hw
    exact ⟨(mem_Ioc.mp hd).1, (mem_Ioc.mp hd).2, hl, he⟩
  · rintro ⟨hl, hu, he, ht⟩
    exact ⟨_, mem_Ioc.mpr ⟨hl, hu⟩, mem_visitAt.mpr ⟨he, rfl, ht⟩⟩

theorem sum_visits {α : Type*} [AddCommMonoid α] (S ℓ : ℝ) (f : BWord → α) :
    ∑ w ∈ visits S ℓ, f w =
      ∑ d ∈ Ioc (lateK S) (lateH S ℓ), ∑ w ∈ visitAt ℓ d, f w := by
  apply sum_biUnion
  intro i _ j _ hij
  refine disjoint_left.mpr fun w hi hj => hij ?_
  exact (mem_visitAt.mp hi).2.1.symm.trans (mem_visitAt.mp hj).2.1

end CollatzLocal.Five
end
