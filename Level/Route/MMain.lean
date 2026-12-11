module

public import Level.Route.Block
public import Level.Route.Correction
public import Level.Route.Lead
public import Level.Route.Step
public import Level.Route.MCost
public import Level.Route.MEncode
public import Level.Route.MEndpoints
public import Level.Route.MFinish
public import Level.Route.MGrowth
public import Level.Route.MIteration
public import Level.Route.MLift
public import Level.Route.MLower
public import Level.Route.MPair
public import Level.Route.MRealize
public import Level.Route.MRepair
public import Level.Route.MRows
public import Level.Route.MStep
public import Level.Route.MUpper

/-!
# Weighted binary routing at quadratic cost

The lower and upper binary moment inequalities are independent of the
inverse tree. The packing and carry lemmas implement each allowed move
by an integer path. Opposed growth on the two sides of the prescribed
residue then bounds the required number of blocks.
-/

@[expose] public section

open Finset CollatzPosDens.Level.FixedTime
namespace Route.Moment

theorem each (n : ℕ) (hn : Window n) : Each n := by
  intro z y hz
  have hhigh : (2 : ℕ) ^ 130 ≤ 2 ^ 70000 :=
    Nat.pow_le_pow_right (by decide : (0 : ℕ) < 2) (by decide : 130 ≤ 70000)
  have hs : Size n := ⟨le_trans (by decide) hn.1, hn.2.trans hhigh⟩
  have hg := grows hn (realizes hn (encodes layout hn hz y)
    (repairs (correct hs hz y leading))) liftBounds (costBound (lower pair) upper)
  exact ⟨hg, grows_neg hg⟩

/-- One block per ternary digit suffices throughout this window. -/
theorem routing {q : ℕ} (hq : 2 ^ 121 ≤ q) (hq' : q ≤ 2 ^ 122) :
    AllRoutes q q :=
  all_at hq hq' (endpoints hq hq') stepBounds each
    (fun a _ => route_step (le_trans (by decide) hq) a (@block))

/-- Unconditional positive density in the final four fifths, with both clocks. -/
theorem density (N : ℕ) :
    ⌊(1 / 2 ^ 2 ^ 253 : ℚ) * N⌋₊ ≤
    #{n ∈ range N | N < 5 * n ∧ Odd n ∧
      ReachWithin collatz 1 n ⌊(10.42818 : ℝ) * Real.log n⌋₊ ∧
      ReachWithin collatzAccel 1 n ⌊(3.47606 : ℝ) * Real.log n⌋₊} :=
  finish (routing (by rw [rowB_q]; norm_num) (by rw [rowB_q]; norm_num)) N

end Route.Moment
