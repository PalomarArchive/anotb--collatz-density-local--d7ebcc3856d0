module

public import Level.Five.LiftStart
public import Level.Five.LiftWarm

/-!
# The warm schedule and the singleton cutoff

The prescribed residue class set is used only to reach the starting
digit. After enough growth of the complementary deficit, every unit
has a trace with the chosen costs.
-/

@[expose] public section

namespace FourRoute

open Real
open Route (P)

/-- At the checked precision the full warm schedule needs only the
relative-density bound and acceptance of the prescribed odd residues. -/
theorem warm_target {q : ℕ} (hq : q = 99652) {G : ℕ → Prop} (S : Finset (ZMod (3 ^ q)))
    (hd : 2 * P q ≤ 2 ^ 30 * S.card)
    (hS : ∀ v : ℕ, Odd v → (v : ZMod (3 ^ q)) ∈ S → G v) :
    BadReal q G 150553 2533749312 1500 := by
  have h := good_start S hd hS
  subst q
  exact warm h

theorem warm_odd {q : ℕ} (hq : q = 99652) (S : Finset (ZMod (3 ^ q)))
    (hd : 2 * P q ≤ 2 ^ 30 * S.card) :
    BadReal q (fun v => Odd v ∧ (v : ZMod (3 ^ q)) ∈ S) 150553 2533749312 1500 :=
  warm_target hq S hd (fun _ ho hv => ⟨ho, hv⟩)

/-- At the singleton cutoff the failure fibers are empty. -/
theorem BadReal.finish {q n e : ℕ} {G : ℕ → Prop} {d : ℝ} (h : BadReal q G n e d)
    (hd : 1.1 * (n : ℝ) ≤ d) {y : ℤ} (hy : ¬ (3 : ℤ) ∣ y) :
    Can q G n e y := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast (Nat.zero_le q).trans_lt h.1
  have hle : ((n - 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
  refine h.can (lt_of_lt_of_le ?_ hd) hy
  rw [P, Nat.cast_pow, Nat.cast_ofNat, log_pow]
  calc
    _ ≤ (n : ℝ) * log 3 := mul_le_mul_of_nonneg_right hle (log_nonneg (by norm_num))
    _ < 1.1 * n := by
      rw [mul_comm (1.1 : ℝ)]
      exact mul_lt_mul_of_pos_left (by linarith only [log_three_lt_d9]) hn

/-- The trace charges the last inverse letter, which the intermediate
cost e did not include. -/
theorem BadReal.trace {q n e : ℕ} {G : ℕ → Prop} {d : ℝ} (h : BadReal q G n e d)
    (hd : 1.1 * (n : ℝ) ≤ d) {u : ℕ} (hu : 0 < u) (hu3 : ¬ 3 ∣ u) :
    ∃ v : ℕ, Trace u v (n - q) (e + 1) ∧ G v := by
  have hy : ¬ (3 : ℤ) ∣ (u : ℤ) := by exact_mod_cast hu3
  exact h.finish hd hy u hu (Int.ModEq.refl _)

end FourRoute
end
