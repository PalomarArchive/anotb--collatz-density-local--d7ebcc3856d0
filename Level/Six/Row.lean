module

public import Level.Six.RowPrefix

/-!
# Schedule for the fixed-time count at exponent 64

The window estimates hold from the first block. At generation 216
the transfer is at level at least 2^54, and the remaining error fits
inside the reserve provided by the late potential.
-/

@[expose] public section

namespace CollatzPosDens.Level.FixedTime

theorem row6_terminal : row6.Terminal6 where
  offTail := Row6.offTail
  start := Row6.start
  gate := Row6.gate
  lmax_ge := fun j _ => Row6.lmax_ge j
  zeta_le := fun j _ => Row6.zeta_le j
  hoeff := fun j _ => Row6.hoeff j
  mT_ge := fun j _ => Row6.mT_ge j
  dT_ge := Row6.dT_ge
  tpack := fun j _ => Row6.tpack j
  toff := Row6.toff
  overlap := Row6.overlap
  grow := fun j _ => Row6.grow j
  clock := Row6.clock
  reserve := Row6.reserve

theorem row6_engine (hmix : Smooth7) : row6.Engine6 := ⟨row6_terminal, hmix⟩

end CollatzPosDens.Level.FixedTime

end
