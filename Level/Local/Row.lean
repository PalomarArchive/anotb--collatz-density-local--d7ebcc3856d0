module

public import Level.Local.Data
public import Level.Local.RowClock
public import Level.Local.RowBudget

/-!
# The fixed-time schedule at K = 7

The block and window formulas, starting height and conductor are in
`RowBase`. The structural estimates are in `RowPack`. The clock uses
the floor 2^127 on the source height. The error sum, terminal charge
and reserve together are strictly below 0.669 at every generation.
-/

@[expose] public section

namespace CollatzPosDens.Level.FixedTime

theorem row7_good : row7.Good7 where
  B_pos := Row7.B_pos
  rad := Row7.rad
  gate := Row7.gate
  k_le := fun j => (Row7.k_mono j).trans (Nat.le_add_right _ _)
  pack := Row7.pack
  offTail := Row7.offTail
  r0_sq := Row7.r0_sq
  dmin0 := Row7.dmin0
  lmax_ge := fun j _ => Row7.lmax_ge j
  zeta_le := fun j _ => Row7.zeta_le j
  hoeff := fun j _ => Row7.hoeff j
  mT_ge := fun j _ => Row7.mT_ge j
  dT_ge := fun j _ => Row7.dT_ge j
  tpack := fun j _ => Row7.tpack j
  toff := fun j _ => Row7.toff j
  overlap := fun j _ => Row7.overlap j
  grow := fun j _ => Row7.grow j
  clock := fun j _ => Row7.clock j
  budget := fun j _ => Row7.budget j

end CollatzPosDens.Level.FixedTime

end
