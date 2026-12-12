module

public import Level.Five.HeadCutTerminal
public import Level.Five.HeadCutVisitFair
public import Level.Five.HeadCutVisitStop

/-!
# One terminal band, summed over all visit counts

At a conductor above the lower band endpoint, the indicator of a
terminal word becomes a test of the remaining bits after the conductor
is reached. The same uniform future bound pays for any discarded head.
-/

@[expose] public section
namespace CollatzLocal.Five
open Finset CollatzPosDens CollatzPosDens.Level.FixedTime

variable {ℓ : ℝ} {H D m n h : ℕ} {V : Finset BWord} {J : Finset ℕ}

/-- A single application of the marked comparison at each head count.
All terminal counts have already been summed before taking the norm. -/
theorem visitMass_energy_of_cap {C : ℝ} (hC : 0 < C)
    (hcap : ∀ a T, (∑ i ∈ Icc a h, reachProb ℓ a T i) ≤ C)
    (hmn : m ≤ n) (hn : n ≤ D)
    (hV : V ⊆ allWords H) (hJ : ∀ w ∈ V, ones w ∈ J)
    (hdepth : ∀ d ∈ J, d + 1158 ≤ m + 1)
    (hB : ∀ i ∈ Ioc m h, H ≤ lateB ℓ i ∧ lateB ℓ i ≤ D) :
    residueAvg D (fun y => detail m n (visitMass D ℓ H V m h) y ^ 2) ≤
      (C ^ 2 * ((0.00001 : ℝ) ^ 2 * ∑ d ∈ J, (1000 / ((m + 1 - d : ℕ) : ℝ)) ^ 5)) *
        ∑ d ∈ J, residueAvg n (fun y => headDensity n H V d y ^ 2) := by
  refine groupMass_head_families_energy hmn hn hV hJ hdepth (Ioc m h)
    (fun i => lateB ℓ i - H) (visitHead ℓ H V) (fun i d => visitAfter ℓ d H i)
    (fun i hi => visitHead_subset hV (hB i hi).1)
    (fun _ _ _ _ => visitAfter_subset ..) ?_ ?_ hC ?_
  · intro i hi w hw v hv
    have hd := hdepth _ (hJ w hw)
    have hm := (mem_Ioc.mp hi).1
    exact visitHead_append_iff hV (hB i hi).1 hw hv (by omega)
  · intro i hi
    obtain ⟨hl, hu⟩ := hB i hi
    omega
  intro a hma _ d hd
  have hda := hdepth d hd
  refine ⟨fun i t => visitAfter ℓ a (H + t) i, ?_, ?_, ?_⟩
  · intro i _ t _
    rw [Nat.sub_sub]
    exact visitAfter_subset ..
  · intro i _ v hv ho
    exact visitAfter_stop_iff (by omega) hv ho
  · intro t
    refine le_trans ?_ (reachProb_Ioc_le m (hcap a (H + t)))
    refine sum_le_sum fun i hi => ?_
    have := (hB i hi).1
    split
    · exact (bmass_visitAfter (by omega) a).le
    exact reachProb_nonneg ..

end CollatzLocal.Five
end
