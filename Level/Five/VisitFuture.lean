module

public import Level.Five.VisitFuturePotential

/-!
# Expected future visits at any location

The recursion exposes one further bit at a time, with at most
`lateB ℓ h` bits left. A zero waits. A one reaches the next count,
where a new visit may be charged at the current total.
-/

@[expose] public section
namespace CollatzLocal.Five
open Finset CollatzPosDens.Level.FixedTime

namespace VisitFuture

private theorem delta_false (ℓ : ℝ) (a T : ℕ) :
    delta ℓ a (T + 1) = delta ℓ a T + 1 := by
  unfold delta
  push_cast
  ring

private theorem delta_true (ℓ : ℝ) (a T : ℕ) :
    delta ℓ (a + 1) (T + 1) = delta ℓ a T + 1 - L3 := by
  unfold delta
  push_cast
  ring

/-- The expected number of visits strictly after count `a`. -/
theorem sum_strict {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (a T h : ℕ) :
    ∑ d ∈ Icc (a + 1) h, reachProb ℓ a T d ≤ waiting (delta ℓ a T) := by
  suffices aux : ∀ r T a : ℕ, lateB ℓ h ≤ T + r →
      ∑ d ∈ Icc (a + 1) h, reachProb ℓ a T d ≤ waiting (delta ℓ a T) from
    aux (lateB ℓ h) T a (by omega)
  intro r
  induction r with
  | zero =>
    intro T a ht
    rw [Nat.add_zero] at ht
    rw [sum_eq_zero]
    · exact waiting_nonneg _
    intro d hd
    obtain ⟨had, hdh⟩ := mem_Icc.mp hd
    exact reachProb_late had ((lateB_mono ℓ hdh).trans ht)
  | succ r ih =>
    intro T a ht
    have hl : lateB ℓ h ≤ T + 1 + r := by omega
    apply (mul_le_mul_iff_of_pos_left (by norm_num : (0 : ℝ) < 2)).mp
    calc
      _ = (∑ d ∈ Icc (a + 1) h, reachProb ℓ a (T + 1) d) +
          ∑ d ∈ Icc (a + 1) h, reachProb ℓ (a + 1) (T + 1) d := by
        rw [mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun _ hd => reachProb_step ℓ (mem_Icc.mp hd).1 T
      _ ≤ waiting (delta ℓ a (T + 1)) + atStop (delta ℓ (a + 1) (T + 1)) :=
        add_le_add (ih _ _ hl) (include_self hℓ (ih _ _ hl))
      _ ≤ _ := by rw [delta_false, delta_true]; exact step _

theorem sum_inclusive {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (a T h : ℕ) :
    ∑ d ∈ Icc a h, reachProb ℓ a T d ≤ atStop (delta ℓ a T) :=
  include_self hℓ (sum_strict hℓ a T h)

end VisitFuture

/-- Uniform bound including the possible visit at the given count and total. -/
theorem sum_reachProb_le {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (a T h : ℕ) :
    ∑ d ∈ Icc a h, reachProb ℓ a T d ≤ 32 :=
  (VisitFuture.sum_inclusive hℓ a T h).trans (VisitFuture.atStop_le _)

end CollatzLocal.Five
end
