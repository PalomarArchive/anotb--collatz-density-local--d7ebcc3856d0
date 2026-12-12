module

public import Level.Five.BabySound
public import Level.Five.BabyTableA
public import Level.Five.BabyTableB
public import Level.Five.BabyTableC
public import Level.Five.BabyTableD

/-!
# Three initial depths of the marked Fourier estimate

All primitive residues are tested, with separate exits for each
possible value of the total. The tables cover the full residue ranges
at depths two, three and four.
-/

@[expose] public section

namespace CollatzLocal.Five

namespace Baby

theorem cover_two : Covers 2 0 (3 ^ 2) := cover2from0

theorem cover_three : Covers 3 0 (3 ^ 3) :=
  cover3from0.append (cover3from9.append cover3from18)

theorem cover_four : Covers 4 0 (3 ^ 4) :=
  (cover4from0.append (cover4from9.append cover4from18)).append
    ((cover4from27.append (cover4from36.append cover4from45)).append
      (cover4from54.append (cover4from63.append cover4from72)))

end Baby

namespace Marked

theorem bound_two : Bound 2 0.66 :=
  (Baby.cover_two.bound (by decide) (by decide)).weaken (by norm_num [Baby.budget, Baby.D])

theorem bound_three : Bound 3 0.45 :=
  (Baby.cover_three.bound (by decide) (by decide)).weaken (by norm_num [Baby.budget, Baby.D])

theorem bound_four : Bound 4 0.30 :=
  (Baby.cover_four.bound (by decide) (by decide)).weaken (by norm_num [Baby.budget, Baby.D])

theorem baby_bounds : Bound 2 0.66 ∧ Bound 3 0.45 ∧ Bound 4 0.30 :=
  ⟨bound_two, bound_three, bound_four⟩

end Marked

end CollatzLocal.Five
end
