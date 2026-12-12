module

public import Level.Local.Transfer

/-!
# Fixed-time terminal hypotheses at K = 6

The full prefix offset estimate is used at every generation. From
generation 216 onwards the final transfer uses the quadratic mixing
profile at level at least 2^54. The potential at that generation is
supplied by the comparison at two consecutive precisions.
-/

@[expose] public section

namespace CollatzPosDens.Level.FixedTime.Sched

structure Terminal6 (σ : Sched) : Prop where
  offTail : ∀ j, 3 ^ (σ.dmaxF j + σ.B (j+1)) * 2 ^ (101+j) ≤ 2 ^ (σ.S j + σ.B (j+1))
  start : σ.aR 216 ≤ (2 : ℝ)^63 + 1
  gate : ∀ J, 216 ≤ J → 2^54 ≤ σ.k J
  lmax_ge : ∀ J, 216 ≤ J → 1 ≤ σ.lmax J
  zeta_le : ∀ J, 216 ≤ J → σ.zeta J ≤ σ.lmax J / mu
  hoeff : ∀ J, 216 ≤ J →
    L3 * √((σ.mT J : ℝ) * Real.log 2 * (σ.lmax J / mu)) ≤ mu * σ.zeta J - mu - σ.mT J
  mT_ge : ∀ J, 216 ≤ J → (σ.W J : ℝ) * 2^100 ≤ 2 ^ σ.mT J
  dT_ge : ∀ J, 216 ≤ J → (σ.lmax J * (1 / mu - 1) + σ.zeta J) / L3 ≤ σ.dT J
  tpack : ∀ J, 216 ≤ J → 3 ^ (σ.k J + σ.dT J + σ.dmaxF J) * 2^40 ≤ 2 ^ σ.S J
  toff : ∀ J, 216 ≤ J → ∀ N : ℕ, (N : ℝ) ≤ σ.lmax J / mu + σ.zeta J →
    3^N * 3 ^ σ.dmaxF J * 2^10 ≤ 2^N * 2 ^ σ.S J
  overlap : ∀ J, 216 ≤ J → σ.aR (J+1) ≤ σ.bR J
  grow : ∀ J, 216 ≤ J → σ.aR J + 1 ≤ σ.aR (J+1)
  clock : ∀ J, 216 ≤ J → (σ.dmaxF J : ℝ) - σ.S J / 2 + mu * σ.zeta J / L3 ≤
    2 ^ (-24 : ℤ) * (σ.S J - σ.dmaxF J * L3)
  reserve : ∀ J, 216 ≤ J → σ.Tm7 J + 2 ^ (-10 : ℤ) ≤ 0.09

structure Engine6 (σ : Sched) : Prop extends σ.Terminal6 where
  smooth : Smooth7

def LatePotential6 (σ : Sched) (t : ℕ) : Prop :=
  ∀ J, 216 ≤ J → (0.09 : ℝ) ≤ σ.Z J t

end CollatzPosDens.Level.FixedTime.Sched

end
