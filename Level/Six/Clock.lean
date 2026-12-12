module

public import Level.Six.Census

/-!
# Reachability from generation 216

Take the first generation whose successor starts strictly above
the requested source height. The overlap inequality covers the
upper endpoint of the selected generation.
-/

@[expose] public section
open Finset
namespace CollatzPosDens.Level.FixedTime.Sched
variable {σ : Sched}

theorem exists_reachable6 (hσ : σ.Engine6) {t : ℕ} (ht : 1 ≤ t) {X : ℝ}
    (hX : (t : ℝ) * 2 ^ σ.aR 216 ≤ X) : ∃ J, 216 ≤ J ∧ σ.Reachable J X t := by
  classical
  have ht0 : (0 : ℝ) < t := by exact_mod_cast ht
  have hX0 : 0 < X := lt_of_lt_of_le (by positivity) hX
  set y := Real.logb 2 (X / t) with hy
  have hy1 : σ.aR 216 ≤ y := by
    rw [hy, Real.le_logb_iff_rpow_le (by norm_num) (by positivity), le_div_iff₀ ht0]
    linarith
  have hgrow : ∀ n : ℕ, σ.aR 216 + n ≤ σ.aR (216 + n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have := hσ.grow (216 + n) (by omega)
      push_cast
      rw [show 216 + (n + 1) = 216 + n + 1 by ring]
      linarith
  have hex : ∃ J, 216 ≤ J ∧ y < σ.aR (J + 1) := by
    obtain ⟨n, hn⟩ := exists_nat_gt (y - σ.aR 216)
    refine ⟨216 + n, by omega, ?_⟩
    have := hgrow (n + 1)
    rw [show 216 + (n + 1) = 216 + n + 1 by ring] at this
    push_cast at this
    linarith
  set J := Nat.find hex with hJ
  obtain ⟨hJ1, hJy⟩ := Nat.find_spec hex
  refine ⟨J, hJ1, reachable_of_mem hX0 ht ?_ ?_⟩
  · rcases Nat.lt_or_ge J 217 with h | h
    · have : J = 216 := by omega
      rw [this]
      exact hy1
    · have hmin := Nat.find_min hex (show J - 1 < J by omega)
      push Not at hmin
      have := hmin (by omega)
      rwa [show J - 1 + 1 = J by omega] at this
  · exact (hJy.trans_le (hσ.overlap J hJ1)).le

end CollatzPosDens.Level.FixedTime.Sched
end
