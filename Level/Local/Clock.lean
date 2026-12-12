module

public import Level.Local.Census

/-!
# Reachability at large scales

Adapted from Level.FixedTime.Clock. The numerical hypotheses and the
mixing estimate are supplied by the reduced schedule.
-/

@[expose] public section
open Finset
namespace CollatzPosDens.Level.FixedTime.Sched
variable {σ : Sched}

theorem exists_reachable7 (hσ : σ.Engine7) {t : ℕ} (ht : 1 ≤ t) {X : ℝ}
    (hX : (t : ℝ) * 2 ^ σ.aR 1 ≤ X) : ∃ J, 1 ≤ J ∧ σ.Reachable J X t := by
  classical
  have ht0 : (0 : ℝ) < t := by exact_mod_cast ht
  have hX0 : 0 < X := lt_of_lt_of_le (by positivity) hX
  set y := Real.logb 2 (X / t) with hy
  have hy1 : σ.aR 1 ≤ y := by
    rw [hy, Real.le_logb_iff_rpow_le (by norm_num) (by positivity), le_div_iff₀ ht0]
    linarith
  have hgrow : ∀ n : ℕ, σ.aR 1 + n ≤ σ.aR (1 + n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have := hσ.grow (1 + n) (by omega)
      push_cast
      rw [show 1 + (n + 1) = 1 + n + 1 by ring]
      linarith
  have hex : ∃ J, 1 ≤ J ∧ y < σ.aR (J + 1) := by
    obtain ⟨n, hn⟩ := exists_nat_gt (y - σ.aR 1)
    refine ⟨n + 1, by omega, ?_⟩
    have := hgrow (n + 1)
    rw [show 1 + (n + 1) = n + 1 + 1 by ring] at this
    push_cast at this
    linarith
  set J := Nat.find hex with hJ
  obtain ⟨hJ1, hJy⟩ := Nat.find_spec hex
  refine ⟨J, hJ1, reachable_of_mem hX0 ht ?_ ?_⟩
  · rcases Nat.lt_or_ge J 2 with h | h
    · have : J = 1 := by omega
      rw [this]
      exact hy1
    · have hmin := Nat.find_min hex (show J - 1 < J by omega)
      push Not at hmin
      have := hmin (by omega)
      rwa [show J - 1 + 1 = J by omega] at this
  · exact (hJy.trans_le (hσ.overlap J hJ1)).le

end CollatzPosDens.Level.FixedTime.Sched
end
