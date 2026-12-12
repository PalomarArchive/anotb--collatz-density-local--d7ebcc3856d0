module

public import Level.Five.HeadCutVisitDefs
public import Level.Five.VisitFutureDefs

/-!
# Conditional mass of a terminal visit

The current count a may already exceed the proposed terminal count.
That case contributes zero. At equality only an empty continuation
can be counted. Keeping that possibility gives an upper bound for any
head, whether or not its own last bit is a one.
-/

@[expose] public section
namespace CollatzLocal.Five
open Finset CollatzPosDens CollatzPosDens.Level.FixedTime

variable {ℓ : ℝ} {a T H D i m h : ℕ} {V : Finset BWord} {C : ℝ}

theorem bmass_visitAfter (hT : T ≤ lateB ℓ i) (a : ℕ) :
    bmass (visitAfter ℓ a T i) = reachProb ℓ a T i := by
  by_cases hi : a ≤ i
  · rw [reachProb, ite_eq_left (And.intro hi hT)]
    rcases hi.eq_or_lt with heq | h
    · subst i
      rw [Nat.sub_self, hitProb_zero]
      split
      · next he => simp [visitAfter, he, allWords, bmass, sum_filter]
      · next he =>
        have hz : visitAfter ℓ a T a = ∅ := by
          refine eq_empty_of_forall_notMem fun v hv => ?_
          obtain ⟨hl, ho, hv⟩ := mem_visitAfter.mp hv
          rcases hv with rfl | hv
          · exact he hl.symm
          obtain ⟨u, rfl⟩ := List.getLast?_eq_some_iff.mp hv
          rw [ones_append, show ones [true] = 1 by rfl] at ho
          omega
        rw [hz, bmass, sum_empty]
    · rw [hitProb_of_pos (by omega : 0 < i - a)]
      refine congrArg bmass ?_
      ext v
      rw [mem_visitAfter, mem_filter, mem_allWords]
      constructor
      · rintro ⟨hl, ho, he⟩
        have hn : v ≠ [] := by rintro rfl; simp at ho; omega
        exact ⟨hl, by omega, he.resolve_left hn⟩
      · rintro ⟨hl, ho, he⟩
        exact ⟨hl, by omega, Or.inr he⟩
  · have hz : visitAfter ℓ a T i = ∅ := by
      refine eq_empty_of_forall_notMem fun v hv => ?_
      have := (mem_visitAfter.mp hv).2.1
      omega
    simp [hz, bmass, reachProb, hi]

theorem reachProb_Ioc_le (m : ℕ) (hcap : (∑ i ∈ Icc a h, reachProb ℓ a T i) ≤ C) :
    (∑ i ∈ Ioc m h, reachProb ℓ a T i) ≤ C := by
  calc
    _ = ∑ i ∈ Ioc m h with a ≤ i, reachProb ℓ a T i := by
      rw [sum_filter]
      refine sum_congr rfl fun i _ => ?_
      by_cases hi : a ≤ i <;> simp [reachProb, hi]
    _ ≤ _ := by
      refine (sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => reachProb_nonneg ℓ a T i)).trans hcap
      intro i hi
      obtain ⟨hi, hai⟩ := mem_filter.mp hi
      exact mem_Icc.mpr ⟨hai, (mem_Ioc.mp hi).2⟩

theorem bmass_visitHead_le (hV : V ⊆ allWords H) (hH : H ≤ lateB ℓ i) :
    bmass (visitHead ℓ H V i) ≤
      ∑ w ∈ V, ((2 : ℝ) ^ w.length)⁻¹ * reachProb ℓ (ones w) H i := by
  have he : (extend V (lateB ℓ i - H)).filter (fun u => u ∈ visitHead ℓ H V i) =
      visitHead ℓ H V i := by
    ext u
    rw [mem_filter]
    exact ⟨And.right, fun hu => ⟨visitHead_subset hV hH hu, hu⟩⟩
  rw [bmass]
  conv_lhs => rw [← he, sum_filter, sum_extend]
  refine sum_le_sum fun w _ => ?_
  rw [← bmass_visitAfter hH, bmass, visitAfter, sum_filter, mul_sum]
  refine sum_le_sum fun v hv => ?_
  by_cases hu : w ++ v ∈ visitHead ℓ H V i
  · have h := (mem_filter.mp (visitAfter_of_append hv hu)).2
    rw [ite_eq_left hu, ite_eq_left h, List.length_append, pow_add, mul_inv]
  · rw [ite_eq_right hu]
    split <;> positivity

theorem visitMass_avg (hB : ∀ i ∈ Ioc m h, lateB ℓ i ≤ D) (H : ℕ) (V : Finset BWord) :
    residueAvg D (visitMass D ℓ H V m h) =
      ∑ i ∈ Ioc m h, bmass (visitHead ℓ H V i) := by
  unfold visitMass
  rw [residueAvg_sum]
  refine sum_congr rfl fun i hi => groupMass_mean fun w hw => ?_
  exact ((ones_le_length w).trans_eq (mem_visitAt.mp (mem_visitHead.mp hw).1).1).trans (hB i hi)

/-- A uniform future bound controls every discarded head, even a head
whose count already lies above the lower band endpoint. -/
theorem visitMass_avg_of_cap (hV : V ⊆ allWords H)
    (hB : ∀ i ∈ Ioc m h, H ≤ lateB ℓ i ∧ lateB ℓ i ≤ D)
    (hcap : ∀ a, (∑ i ∈ Icc a h, reachProb ℓ a H i) ≤ C) :
    residueAvg D (visitMass D ℓ H V m h) ≤ C * bmass V := by
  rw [visitMass_avg (fun i hi => (hB i hi).2)]
  refine (sum_le_sum fun i hi => bmass_visitHead_le hV (hB i hi).1).trans ?_
  rw [sum_comm, bmass, mul_sum]
  refine sum_le_sum fun w _ => ?_
  rw [← mul_sum, mul_comm C]
  exact mul_le_mul_of_nonneg_left (reachProb_Ioc_le m (hcap (ones w))) (by positivity)

theorem visitMass_avg_trivial (hV : V ⊆ allWords H)
    (hB : ∀ i ∈ Ioc m h, H ≤ lateB ℓ i ∧ lateB ℓ i ≤ D) :
    residueAvg D (visitMass D ℓ H V m h) ≤ (h : ℝ) * bmass V := by
  rw [visitMass_avg (fun i hi => (hB i hi).2)]
  have he (i : ℕ) (hi : i ∈ Ioc m h) : bmass (visitHead ℓ H V i) ≤ bmass V := by
    refine le_trans ?_ (bmass_extend V (lateB ℓ i - H)).le
    exact sum_le_sum_of_subset_of_nonneg (visitHead_subset hV (hB i hi).1)
      (fun _ _ _ => by positivity)
  refine (sum_le_sum he).trans ?_
  rw [sum_const, nsmul_eq_mul, Nat.card_Ioc]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _))
    (sum_nonneg fun _ _ => by positivity)

end CollatzLocal.Five
end
