module

public import Level.Local.Window
public import Level.Local.Row
public import Level.Local.Mix
public import Level.Dyadic.Cubic
public import Level.ShortRoute.Seed

/-!
# Positive density with the exponent 128

Both clocks hold for the same odd starts in the open interval (N/5,N).
-/

@[expose] public section
open Finset CollatzPosDens CollatzPosDens.Level.FixedTime

namespace CollatzLocal

theorem smooth : Smooth7 := smooth7_of_cubic fun s hs x hx =>
  Binary.cubic s (lt_of_lt_of_le (Nat.two_pow_pos _) hs) x hx

theorem engine : row7.Engine7 := ⟨row7_good, smooth⟩

theorem density7 (N : ℕ) :
    ⌊(1 / 2 ^ 2 ^ 128 : ℚ) * N⌋₊ ≤
    #{n ∈ range N | N < 5*n ∧ Odd n ∧
      ReachWithin collatz 1 n ⌊(10.42818:ℝ)*Real.log n⌋₊ ∧
      ReachWithin collatzAccel 1 n ⌊(3.47606:ℝ)*Real.log n⌋₊} := by
  have hq : row7.q ≤ 5*2^55 := by rw [row7_q]; norm_num
  have hseed := ShortRoute.formAq (by rw [row7_q]; norm_num : 2^57 ≤ row7.q) hq
  have hbound := ShortRoute.seed_bounds hq
  have hstart : row7.aR 1 ≤ ((2^127:ℕ):ℝ)+1 := by
    exact row7_start.trans (by norm_num)
  exact Sched.band_density_of_formAq7 engine (c:=2^127) (e:=128) le_rfl hseed hstart
    hbound.1 hbound.2.1 hbound.2.2 N

end CollatzLocal
end
