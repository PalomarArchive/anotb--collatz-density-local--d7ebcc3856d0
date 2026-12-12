module

public import Level.Five.HeadBoundSum
public import Level.Five.HeadBoundCost
public import Level.Five.HeadCut
public import Level.Five.MarkedStream

/-!
# A single retained band for one or two horizons

At conductor `a`, the continuation after a head of count `d` has
precision `a - d`. The difference of two horizons restricts its total
to one interval. Thus both estimates use the same power bound.
-/

@[expose] public section

namespace CollatzLocal.Five

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime

variable {H m n D B B' : ℕ} {V : Finset BWord} {J : Finset ℕ}

/-- Squared mean of a retained band of the completed binary law. -/
theorem groupMass_extend_energy (hmn : m < n) (hn : n ≤ D) (hV : V ⊆ allWords H)
    (hJ : ∀ w ∈ V, ones w ∈ J) (hdepth : ∀ d ∈ J, d + 1158 ≤ m + 1)
    (hHB : H ≤ B) (hBD : B ≤ D) :
    residueAvg D (fun y => detail m n (groupMass D (extend V (B - H))) y ^ 2) ≤
      ((0.00001 : ℝ) ^ 2 * ∑ d ∈ J, (1000 / ((m + 1 - d : ℕ) : ℝ)) ^ 5) *
        ∑ d ∈ J, residueAvg n (fun y => headDensity n H V d y ^ 2) := by
  refine head_power_energy hmn.le hn _ H V J hdepth ?_
  intro a hma han ξ hξ
  have hD : H + (B - H) ≤ D := by omega
  refine ⟨fun d => Marked.shiftedStream a d H (B - H) ξ,
    groupMass_extend_fxDft hV hJ hD (han.trans hn) hξ, ?_⟩
  intro d hd
  have := hdepth d hd
  exact Marked.shiftedStream_sq (by omega) H (B - H) hξ

/-- The difference retains one interval mark, so no doubling is needed. -/
theorem groupMass_extend_sub_energy (hmn : m < n) (hn : n ≤ D) (hV : V ⊆ allWords H)
    (hJ : ∀ w ∈ V, ones w ∈ J) (hdepth : ∀ d ∈ J, d + 1158 ≤ m + 1)
    (hHB : H ≤ B) (hBB' : B ≤ B') (hB'D : B' ≤ D) :
    residueAvg D (fun y => detail m n (fun z =>
        groupMass D (extend V (B' - H)) z - groupMass D (extend V (B - H)) z) y ^ 2) ≤
      ((0.00001 : ℝ) ^ 2 * ∑ d ∈ J, (1000 / ((m + 1 - d : ℕ) : ℝ)) ^ 5) *
        ∑ d ∈ J, residueAvg n (fun y => headDensity n H V d y ^ 2) := by
  refine head_power_energy hmn.le hn _ H V J hdepth ?_
  intro a hma han ξ hξ
  have hD' : H + (B' - H) ≤ D := by omega
  have hD : H + (B - H) ≤ D := by omega
  refine ⟨fun d => Marked.shiftedStream a d H (B' - H) ξ - Marked.shiftedStream a d H (B - H) ξ,
    groupMass_extend_sub_fxDft hV hJ hD' hD (han.trans hn) hξ, ?_⟩
  intro d hd
  have := hdepth d hd
  exact Marked.shiftedStream_sub_sq (by omega) H (Nat.sub_le_sub_right hBB' H) hξ

namespace Entry

variable {b : Band} {x : Stage}

/-- The energy charged in an entry band with only the longer horizon. -/
theorem Band.Valid.goodHeads_energy (h : b.Valid x) (hn : b.n ≤ D)
    (hHB : b.H ≤ B) (hBD : B ≤ D) :
    residueAvg D (fun y => detail b.m b.n (groupMass D
        (extend (goodHeads ((2 : ℝ) ^ x.c) b.H b.w) (B - b.H))) y ^ 2) ≤
      (6716 + 7000 * (x.c : ℝ)) / 2616 * (0.00001 : ℝ) ^ 2 * b.integral :=
  (groupMass_extend_energy h.1 hn (goodHeads_subset _ _ _) (fun _ hv => b.count_mem hv)
    h.head_depth hHB hBD).trans (h.head_charge (goodHeads_subset_safe _ _ _))

/-- On a joint entry band the same heads are extended to both horizons. -/
theorem Band.Valid.goodHeads_sub_energy (h : b.Valid x) (hn : b.n ≤ D)
    (hHB : b.H ≤ B) (hBB' : B ≤ B') (hB'D : B' ≤ D) :
    residueAvg D (fun y => detail b.m b.n (fun z =>
        groupMass D (extend (goodHeads ((2 : ℝ) ^ x.c) b.H b.w) (B' - b.H)) z -
        groupMass D (extend (goodHeads ((2 : ℝ) ^ x.c) b.H b.w) (B - b.H)) z) y ^ 2) ≤
      (6716 + 7000 * (x.c : ℝ)) / 2616 * (0.00001 : ℝ) ^ 2 * b.integral :=
  (groupMass_extend_sub_energy h.1 hn (goodHeads_subset _ _ _) (fun _ hv => b.count_mem hv)
    h.head_depth hHB hBB' hB'D).trans (h.head_charge (goodHeads_subset_safe _ _ _))

end Entry

end CollatzLocal.Five
end
