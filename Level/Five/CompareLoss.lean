module

public import Level.Five.FiltersLow
public import Level.Five.CompareBits

/-!
# Trimming the first two blocks

Projection to the lower count of the first block is the same with
or without an arbitrary suffix on every retained head. An omitted
set costs its binary probability in absolute mean at any precision.
-/

@[expose] public section
namespace CollatzLocal.Five

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime

variable {D B C k h Q : ℕ} {U V W : Finset BWord} {t : ℕ} {K : ℝ}

/-- Absolute mean distance in the ambient finite group. -/
noncomputable def avgDist (f g : ResidueGroup D → ℝ) : ℝ :=
  residueAvg D (fun y => |f y - g y|)

theorem avgDist_flip (f g : ResidueGroup D → ℝ) : avgDist f g = avgDist g f := by
  unfold avgDist
  simp only [abs_sub_comm (f _) (g _)]

theorem avgDist_tri (f g h : ResidueGroup D → ℝ) :
    avgDist f h ≤ avgDist f g + avgDist g h := by
  unfold avgDist
  rw [← residueAvg_add]
  exact residueAvg_mono (fun y => abs_sub_le _ _ _)

theorem avgDist_proj (k : ℕ) (f g : ResidueGroup D → ℝ) :
    avgDist (proj k f) (proj k g) ≤ avgDist f g := by
  have h := residueAvg_abs_proj_le k (fun y => f y - g y)
  rw [proj_sub] at h
  exact h

theorem avgDist_trim (hU : U ⊆ allWords B) (hu : ∀ w ∈ U, ones w ≤ h) (hD : B ≤ D) :
    avgDist (proj h (bits D B)) (groupMass D U) ≤ 1 - bmass U := by
  have hr := avgDist_proj h (bits D B) (groupMass D U)
  rw [proj_groupMass_of_le hu] at hr
  exact hr.trans_eq (groupMass_lost hU hD)

theorem avgDist_below (hU : U ⊆ allWords B) (hl : ∀ w ∈ U, k ≤ ones w)
    (hBC : B ≤ C) (hD : C ≤ D) :
    avgDist (proj k (bits D C)) (proj k (bits D B)) ≤ 2 * (1 - bmass U) := by
  have hC : B + (C - B) ≤ D := by omega
  have hlong := avgDist_proj k (bits D C) (groupMass D (extend U (C - B)))
  rw [proj_groupMass_extend hU hl hC] at hlong
  have hleft := hlong.trans_eq ((extended_loss hU hBC hD).trans (mass_complement hU))
  have hright := (avgDist_proj k (bits D B) (groupMass D U)).trans_eq
    (groupMass_lost hU (hBC.trans hD))
  rw [two_mul]
  refine (avgDist_tri _ (proj k (groupMass D U)) _).trans (add_le_add hleft ?_)
  rwa [avgDist_flip]

theorem weigh_distance {f g : ResidueGroup D → ℝ}
    (hf : proj Q f = f) (hg : proj Q g = g) (hq : Q ≤ D)
    (hs : Spaced Q K t W) :
    |weigh t W f - weigh t W g| ≤ K * avgDist f g := by
  rw [← weigh_sub]
  exact hs.abs_le ((through_fixed hq hf).sub (through_fixed hq hg))

theorem weigh_trim (hU : U ⊆ allWords B) (hu : ∀ w ∈ U, ones w ≤ h) (hD : B ≤ D)
    (hh : h ≤ Q) (hq : Q ≤ D) (hs : Spaced Q K t W) (hk : 0 ≤ K) :
    |weigh t W (groupMass D U) - weigh t W (proj h (bits D B))| ≤ K * (1 - bmass U) := by
  rw [abs_sub_comm]
  exact (weigh_distance (proj_finer hh _) (proj_of_fixed_of_le hh
    (proj_groupMass_of_le hu)) hq hs).trans
      (mul_le_mul_of_nonneg_left (avgDist_trim hU hu hD) hk)

theorem weigh_joint_low (hU : U ⊆ allWords B) (hl : ∀ w ∈ U, k ≤ ones w)
    (hBC : B ≤ C) (hD : C ≤ D) (hkq : k ≤ Q) (hq : Q ≤ D)
    (hs : Spaced Q K t W) (hk : 0 ≤ K) :
    |weigh t W (proj k (bits D C)) - weigh t W (proj k (bits D B))| ≤
      K * (2 * (1 - bmass U)) :=
  (weigh_distance (proj_finer hkq _) (proj_finer hkq _) hq hs).trans
    (mul_le_mul_of_nonneg_left (avgDist_below hU hl hBC hD) hk)

theorem weigh_two_windows (hU : U ⊆ allWords B) (hV : V ⊆ allWords C)
    (hu : ∀ w ∈ U, ones w ≤ h) (hl : ∀ w ∈ U, k ≤ ones w)
    (huv : ∀ w ∈ concat U V, ones w ≤ Q) (hD : B + C ≤ D)
    (hkh : k ≤ h) (hh : h ≤ Q) (hq : Q ≤ D)
    (hs : Spaced Q K t W) (hk : 0 ≤ K) :
    |weigh t W (groupMass D (concat U V)) - weigh t W (groupMass D U)| ≤
      |weigh t W (detail k Q (joint D h B (B + C)))| +
        K * (4 * (1 - bmass U) + (1 - bmass V)) := by
  have h₁ := weigh_trim hU hu ((Nat.le_add_right B C).trans hD) hh hq hs hk
  have h₂ := weigh_trim (concat_words hU hV) huv hD le_rfl hq hs hk
  have h₃ := weigh_joint_low hU hl (Nat.le_add_right B C) hD (hkh.trans hh) hq hs hk
  have hmul : K * (1 - bmass (concat U V)) ≤ K * ((1 - bmass U) + (1 - bmass V)) := by
    rw [concat_mass hU]
    apply mul_le_mul_of_nonneg_left _ hk
    have h₄ : 0 ≤ 1 - bmass U := by
      rw [← mass_complement hU]
      unfold bmass
      positivity
    have h₅ : 0 ≤ 1 - bmass V := by
      rw [← mass_complement hV]
      unfold bmass
      positivity
    linarith only [mul_nonneg h₄ h₅]
  unfold detail joint
  simp only [proj_sub, proj_finer hh, proj_coarser hkh, weigh_sub]
  have htmp := h₂.trans hmul
  have hmain := le_abs_self
    ((weigh t W (proj Q (bits D (B + C))) - weigh t W (proj h (bits D B))) -
      (weigh t W (proj k (bits D (B + C))) - weigh t W (proj k (bits D B))))
  have hneg := neg_le_abs
    ((weigh t W (proj Q (bits D (B + C))) - weigh t W (proj h (bits D B))) -
      (weigh t W (proj k (bits D (B + C))) - weigh t W (proj k (bits D B))))
  obtain ⟨hl₁, hr₁⟩ := abs_le.mp h₁
  obtain ⟨hl₂, hr₂⟩ := abs_le.mp htmp
  obtain ⟨hl₃, hr₃⟩ := abs_le.mp h₃
  exact abs_le.mpr ⟨by linarith only [hneg, hr₁, hl₂, hl₃],
    by linarith only [hmain, hl₁, hr₂, hr₃]⟩

end CollatzLocal.Five
end
