module

public import Level.Route.Finish
public import Level.Route.Cover
public import Level.Route.Iteration
public import Level.Route.Block
public import Level.Route.Step

/-! # The localized Collatz count from additive routing -/

@[expose] public section
open Finset CollatzPosDens.Level.FixedTime
namespace Route

theorem routing {q : ℕ} (h : 2 ^ 120 ≤ q) (h' : q ≤ 2 ^ 122) :
    AllRoutes q (2 ^ 65531) :=
  all_at h h' (fun _ hs => covers hs) (fun a _ => route_step h a (@block))

theorem additive_density (N : ℕ) :
    ⌊(1 / 2 ^ 2 ^ 131100 : ℚ) * N⌋₊ ≤
    #{n ∈ range N | N < 5 * n ∧ Odd n ∧
      ReachWithin collatz 1 n ⌊(10.42818 : ℝ) * Real.log n⌋₊ ∧
      ReachWithin collatzAccel 1 n ⌊(3.47606 : ℝ) * Real.log n⌋₊} :=
  finish (i := 2 ^ 65531) Nat.one_le_two_pow
    (Nat.pow_le_pow_right (by decide) (by decide))
    (routing (by rw [rowB_q]; norm_num) (by rw [rowB_q]; norm_num)) N

end Route
