module

public import Level.Five.FirstUpper
public import Level.Five.Sweep
public import Level.Five.EntryPrice
public import Level.Five.ClockTrace

/-!
# Selecting a routed seed at precision 99,652

The initial selection is independent of all later estimates. The last
lemma identifies precisely where comparison of subsequent levels starts.
-/

@[expose] public section
namespace CollatzLocal.Five

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime

private theorem uncharge {q : ℕ} (hq : q = 99652) {σ : Sched} (hi : Initial σ)
    (t : ℕ) (hc : 0.62 ≤ Initial.charge σ q (t : ResidueGroup q)) :
    0.62 + 0.18 * (∑ w ∈ σ.fam 0, rawTerm t w) ≤ ∑ w ∈ σ.fam 1, rawTerm t w := by
  have hw₁ : ∀ w ∈ σ.fam 1, ones w ≤ q :=
    fun _ hw => (hi.second_counts hw).2.2.trans hq.ge
  have hw₀ : ∀ w ∈ σ.fam 0, ones w ≤ q :=
    fun _ hw => (hi.first_shape hw).2.2.1.trans (by omega)
  rw [Initial.charge, groupMass_cast hw₁, groupMass_cast hw₀] at hc
  exact le_sub_iff_add_le.mp hc

theorem chosen_start {q : ℕ} (hq : q = 99652) {u : ℕ}
    (hu : 0 < u) (hu3 : ¬3 ∣ u) :
    ∃ t : ℕ, FourRoute.Trace u t 5791673 3752023969 ∧ Odd t ∧
      0.62 + 0.18 * massAt t 0 ≤ massAt t 1 ∧
      residueReduction (by omega : 8 ≤ q) (t : ResidueGroup q) = Sched.r6275 := by
  let S := univ.filter (fun y : ResidueGroup q =>
    residueReduction (by omega : 8 ≤ q) y = Sched.r6275 ∧ 0.62 ≤ Initial.charge row5 q y)
  have hs : 3 ^ q ≤ 2 ^ 30 * S.card := initial.many hq.ge
  have hd : 2 * Route.P q ≤ 2 ^ 30 * S.card := by
    have he : 3 * Route.P q = 3 ^ q := by
      unfold Route.P
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ q)]
    exact le_trans (Nat.mul_le_mul_right _ (by decide : 2 ≤ 3)) (he.trans_le hs)
  obtain ⟨t, h, ht, hm⟩ := FourRoute.route_to_set hq S hd hu hu3
  obtain ⟨hy, hc⟩ := (mem_filter.mp hm).2
  refine ⟨t, h, ht, ?_, hy⟩
  exact uncharge hq initial t hc

theorem selected_seed :
    ∃ t : ℕ, FourRoute.Trace 1 t 5791673 3752023969 ∧
      ClockSeed t 5791673 (5791673 + 3752023969) ∧ 3740000000 ≤ Real.logb 2 t ∧
      0.62 + 0.18 * massAt t 0 ≤ massAt t 1 := by
  obtain ⟨t, h, ht, hm, _⟩ :=
    chosen_start (q := 99652) rfl (u := 1) (by decide) (by decide)
  exact ⟨t, h, clockSeed_99652 ht h, clockSeed_99652_tall h, hm⟩

theorem selected_entry
    (compare : ∀ t : ℕ, FourRoute.Trace 1 t 5791673 3752023969 → Odd t →
      0.62 + 0.18 * massAt t 0 ≤ massAt t 1 → EntryComparison (massAt t)) :
    ∃ t : ℕ, FourRoute.Trace 1 t 5791673 3752023969 ∧
      ClockSeed t 5791673 (5791673 + 3752023969) ∧ 3740000000 ≤ Real.logb 2 t ∧
      0.14 ≤ massAt t 96 ∧ massAt t 95 ≤ 2 * massAt t 96 := by
  obtain ⟨t, h, hs, ht, hm⟩ := selected_seed
  exact ⟨t, h, hs, ht, entry_handoff (massAt_nonneg t 0) hm (compare t h hs.odd hm)⟩

end CollatzLocal.Five
end
