module

public import Level.Five.HeadCollisionDefs
public import Level.Five.PrefixMarkDefs

/-!
# Binary Fourier averages with a cutoff on the count

The normalization stays at the full binary mass, including paths that
have not yet reached the required count.
-/

@[expose] public section
namespace CollatzLocal.Five.Marked
open Finset CollatzPosDens CollatzPosDens.Level.FixedTime

noncomputable def stream (s L : ℕ) (y : ResidueGroup s) : ℂ :=
  ((2 : ℂ) ^ L)⁻¹ * ∑ v ∈ allWords L with s ≤ ones v,
    fxChar s (-(headResidue s v * y))

noncomputable def shiftedStream (a d H L : ℕ) (ξ : ResidueGroup a) : ℂ :=
  ((2 : ℂ) ^ L)⁻¹ * ∑ v ∈ allWords L with a - d ≤ ones v,
    fxChar a (-(headResidue a v * (3 ^ d * (ξ * 2⁻¹ ^ H))))

theorem headResidue_append (s : ℕ) (u v : BWord) :
    headResidue s (u ++ v) = headResidue s u +
      3 ^ ones u * 2⁻¹ ^ u.length * headResidue s v := by
  have h : (⟨boff (u ++ v), boff_mem_dyadic _⟩ : dyadicRationals) =
      ⟨boff u, boff_mem_dyadic _⟩ + ⟨bwt u, bwt_mem_dyadic _⟩ * ⟨boff v, boff_mem_dyadic _⟩ :=
    Subtype.ext (boff_append u v)
  rw [headResidue, h, map_add, map_mul, dyadicRed_bwt]
  rfl

end CollatzLocal.Five.Marked
end
