module

public import Level.Advance.Window
public import Level.FixedTime.Rows
public import CollatzPosDens.FourierDecay.ChPrimitiveDecay

/-!
# Mixing and schedule interfaces at the reduced conductor

The schedule and residue definitions are those of Level.FixedTime.
We isolate the hypotheses that change at the smaller gate.
-/

@[expose] public section
open Finset

namespace CollatzPosDens

def Cubic7 : Prop :=
  ∀ s : ℕ, 2^51 ≤ s → ∀ x : ResidueGroup s, IsResidueUnit x →
    ‖refLawDft s x‖ ≤ (2:ℝ)^84/(s:ℝ)^3

noncomputable def mix7 (m : ℕ) : ℝ := (2:ℝ)^68/(m:ℝ)^2

def Smooth7 : Prop :=
  ∀ {m n : ℕ}, 2^54 ≤ m → ∀ h : m ≤ n,
    residueAvg n (fun y => |refDensity n y - refDensity m (residueReduction h y)|) ≤ mix7 m

namespace Level.FixedTime
namespace Sched

variable (σ : Sched)

noncomputable def E7 (J : ℕ) : ℝ :=
  (3 / 4 + 2 ^ (-39 : ℤ)) * σ.W J * (mix7 (σ.k J) + mix7 (σ.k (J + 1)) +
    2 * Real.exp (-2 * (σ.r (J + 1) : ℝ) ^ 2 / σ.B (J + 1)))

/-- The terminal error `T_J`. -/
noncomputable def Tm7 (J : ℕ) : ℝ :=
  (3 / 4 + 2 ^ (-39 : ℤ)) * (2 * σ.W J * mix7 (σ.k J) + 2 ^ (-98 : ℤ))

/-- **The numerical properties of a schedule** used by the analysis. -/
structure Good7 : Prop where
  B_pos : ∀ j, 1 ≤ σ.B j
  rad : ∀ j, 2 * σ.r j ≤ σ.B j
  gate : ∀ J, 2^54 ≤ σ.k J
  k_le : ∀ J, σ.k J ≤ σ.k (J + 1) + σ.dmaxB (J + 1)
  /-- (F2) propagation packing -/
  pack : ∀ J, 3 ^ (σ.k (J + 1) + σ.dmaxB (J + 1) + σ.dmaxF J) * 2 ^ 40 ≤ 2 ^ σ.S J
  /-- offsets stay pinned: `wt(prefix) · off(block) ≤ 2^{-(101+J)}` -/
  offTail : ∀ J, 3 ^ (σ.dmaxF J + σ.B (J + 1)) * 2 ^ (101 + J) ≤ 2 ^ (σ.S J + σ.B (J + 1))
  /-- generation-0 clipping `κ_0 ≥ 16` -/
  r0_sq : 8 * σ.B 0 ≤ σ.r 0 ^ 2
  dmin0 : 8 ≤ σ.dminB 0
  lmax_ge : ∀ J, 1 ≤ J → 1 ≤ σ.lmax J
  zeta_le : ∀ J, 1 ≤ J → σ.zeta J ≤ σ.lmax J / mu
  /-- the Hoeffding term of the deficit is `≤ 2^{-m_J}` -/
  hoeff : ∀ J, 1 ≤ J →
    L3 * √((σ.mT J : ℝ) * Real.log 2 * (σ.lmax J / mu)) ≤ mu * σ.zeta J - mu - σ.mT J
  mT_ge : ∀ J, 1 ≤ J → (σ.W J : ℝ) * 2 ^ 100 ≤ 2 ^ σ.mT J
  dT_ge : ∀ J, 1 ≤ J → (σ.lmax J * (1 / mu - 1) + σ.zeta J) / L3 ≤ σ.dT J
  /-- terminal packing -/
  tpack : ∀ J, 1 ≤ J → 3 ^ (σ.k J + σ.dT J + σ.dmaxF J) * 2 ^ 40 ≤ 2 ^ σ.S J
  /-- terminal offsets are negligible against the sources (window) -/
  toff : ∀ J, 1 ≤ J → ∀ N : ℕ, (N : ℝ) ≤ σ.lmax J / mu + σ.zeta J →
    3 ^ N * 3 ^ σ.dmaxF J * 2 ^ 10 ≤ 2 ^ N * 2 ^ σ.S J
  /-- reachability intervals overlap -/
  overlap : ∀ J, 1 ≤ J → σ.aR (J + 1) ≤ σ.bR J
  grow : ∀ J, 1 ≤ J → σ.aR J + 1 ≤ σ.aR (J + 1)
  /-- odd-count excess against the source height -/
  clock : ∀ J, 1 ≤ J → (σ.dmaxF J : ℝ) - σ.S J / 2 + mu * σ.zeta J / L3 ≤
    2 ^ (-52 : ℤ) * max ((2:ℝ)^127) (σ.S J - σ.dmaxF J * L3)
  /-- the certified budget with reserve `2^{-10}` -/
  budget : ∀ J, 1 ≤ J → ∑ j ∈ range J, σ.E7 j + σ.Tm7 J + 2 ^ (-10 : ℤ) ≤ 8763 / 10000

end Sched
end Level.FixedTime
end CollatzPosDens
end
