module

public import Level.Five.MarkedStreamCore

/-!
# Binary streams as Fourier transforms with a single mark

The prefix count lowers the ambient precision. The factor coming from
the prefix length survives the reduction as an invertible multiplier.
Taking a difference of two horizons restricts the total to one interval.
-/

@[expose] public section
namespace CollatzLocal.Five.Marked
open Finset CollatzPosDens CollatzPosDens.Level.FixedTime

theorem dft_sub (s : ℕ) (x : ResidueGroup s) {f g : ℕ → ℂ}
    (hf : Bounded f) (hg : Bounded g) :
    dft s x f - dft s x g = dft s x (fun n => f n - g n) := by
  unfold dft core
  rw [← (hf.summable_norm s s x).of_norm.tsum_sub (hg.summable_norm s s x).of_norm]
  refine tsum_congr fun w => ?_
  rw [term, term, term, mul_sub]

theorem dft_through_sub {L L' : ℕ} (h : L ≤ L') (s : ℕ) (x : ResidueGroup s)
    {f : ℕ → ℂ} (hf : Bounded f) :
    dft s x (through L' f) - dft s x (through L f) =
      dft s x (fun n => if L < n ∧ n ≤ L' then f n else 0) := by
  rw [dft_sub _ _ (hf.through L') (hf.through L)]
  refine congrArg (dft s x) (funext fun n => ?_)
  rcases le_or_gt n L with hn | hn
  · simp [through, hn, hn.trans h, not_lt.mpr hn]
  · simp [through, hn, not_le.mpr hn]

theorem stream_mark_eq (s L : ℕ) (y : ResidueGroup s) {f : ℕ → ℂ} (hf : Bounded f) :
    ((2 : ℂ) ^ L)⁻¹ * (∑ v ∈ allWords L with s ≤ ones v,
      fxChar s (-(headResidue s v * y)) * f (stop s v)) =
        dft s y (through L f) :=
  core_through L y (by rw [three_pow_self_residueGroup, zero_mul]) hf

theorem through_one (L : ℕ) :
    through L (fun _ => 1) = (fun n => if n ≤ L then 1 else 0) := rfl

theorem stream_eq (s L : ℕ) (y : ResidueGroup s) :
    stream s L y = dft s y (fun n => if n ≤ L then 1 else 0) := by
  simpa only [stream, through_one, mul_one] using
    stream_mark_eq s L y (f := fun _ => 1) (fun _ => by simp)

theorem stream_sub_eq {L L' : ℕ} (s : ℕ) (h : L ≤ L') (y : ResidueGroup s) :
    stream s L' y - stream s L y =
      dft s y (fun n => if L < n ∧ n ≤ L' then 1 else 0) := by
  rw [stream_eq, stream_eq]
  exact dft_through_sub h s y (f := fun _ => 1) (fun _ => by simp)

theorem reduction_inv_two_pow {r a : ℕ} (hle : r ≤ a) (H : ℕ) :
    residueReduction hle ((2 : ResidueGroup a)⁻¹ ^ H) = 2⁻¹ ^ H := by
  have h := congrArg (residueReduction hle) (two_pow_mul_inv_two_pow a H)
  rw [map_mul, map_pow, map_ofNat, map_one] at h
  exact ((isUnit_two_residueGroup r).pow H).mul_left_cancel
    (h.trans (two_pow_mul_inv_two_pow r H).symm)

theorem shiftedStream_mark_eq {a d : ℕ} (hd : d ≤ a) (H L : ℕ) (ξ : ResidueGroup a)
    {f : ℕ → ℂ} (hf : Bounded f) :
    ((2 : ℂ) ^ L)⁻¹ * (∑ v ∈ allWords L with a - d ≤ ones v,
      fxChar a (-(headResidue a v * (3 ^ d * (ξ * 2⁻¹ ^ H)))) * f (stop (a - d) v)) =
      dft (a - d) (residueReduction (Nat.sub_le a d) ξ * 2⁻¹ ^ H) (through L f) := by
  have hx : 3 ^ (a - d) * (3 ^ d * (ξ * 2⁻¹ ^ H)) = 0 := by
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hd, three_pow_self_residueGroup, zero_mul]
  have red (r : ℕ) (he : r + d = a) (hle : r ≤ a) :
      core a r (3 ^ d * (ξ * 2⁻¹ ^ H)) (through L f) =
        dft r (residueReduction hle (ξ * 2⁻¹ ^ H)) (through L f) := by
    subst a
    exact core_reduce r d _ _
  rw [core_through _ _ hx hf, red _ (Nat.sub_add_cancel hd) (Nat.sub_le a d), map_mul,
    reduction_inv_two_pow]

theorem shiftedStream_eq {a d : ℕ} (hd : d ≤ a) (H L : ℕ) (ξ : ResidueGroup a) :
    shiftedStream a d H L ξ =
      dft (a - d) (residueReduction (Nat.sub_le a d) ξ * 2⁻¹ ^ H)
        (fun n => if n ≤ L then 1 else 0) := by
  simpa only [shiftedStream, through_one, mul_one] using
    shiftedStream_mark_eq hd H L ξ (f := fun _ => 1) (fun _ => by simp)

theorem shiftedStream_sub_eq {a d L L' : ℕ} (hd : d ≤ a) (H : ℕ) (h : L ≤ L')
    (ξ : ResidueGroup a) :
    shiftedStream a d H L' ξ - shiftedStream a d H L ξ =
      dft (a - d) (residueReduction (Nat.sub_le a d) ξ * 2⁻¹ ^ H)
        (fun n => if L < n ∧ n ≤ L' then 1 else 0) := by
  rw [shiftedStream_eq hd, shiftedStream_eq hd]
  exact dft_through_sub h _ _ (f := fun _ => 1) (fun _ => by simp)

end CollatzLocal.Five.Marked
end
