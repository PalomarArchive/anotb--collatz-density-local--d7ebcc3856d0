module

public import Level.Five.HeadClipIntegral
public import Level.Five.HeadStop
public import Level.FixedTime.Schedule
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Binary heads passing both tests

A head fails at the first multiplier crossing or has a total count
outside the allowed window. The two costs are bounded separately.
-/

@[expose] public section

namespace CollatzLocal.Five

open Finset CollatzPosDens.Level.FixedTime

/-- The multiplier barrier is strict and the count window is closed. -/
noncomputable def goodHeads (B : ℝ) (H w : ℕ) : Finset BWord :=
  (safeHeads B H).filter (fun v => winLo H w ≤ ones v ∧ ones v ≤ winHi H w)

theorem mem_goodHeads {B : ℝ} {H w : ℕ} {v : BWord} :
    v ∈ goodHeads B H w ↔
      v.length = H ∧ HeadSafe B v ∧ winLo H w ≤ ones v ∧ ones v ≤ winHi H w := by
  rw [goodHeads, mem_filter, mem_safeHeads, and_assoc]

theorem goodHeads_subset_safe (B : ℝ) (H w : ℕ) :
    goodHeads B H w ⊆ safeHeads B H := filter_subset _ _

theorem goodHeads_subset (B : ℝ) (H w : ℕ) :
    goodHeads B H w ⊆ allWords H :=
  fun _ hv => mem_allWords.mpr (mem_goodHeads.mp hv).1

private theorem full_mass (H : ℕ) : bmass (allWords H) = 1 := by
  rw [bmass, sum_congr rfl (fun v hv => by rw [mem_allWords.mp hv]), sum_const,
    card_allWords, nsmul_eq_mul]
  push_cast
  field_simp

private theorem complement_mass {H : ℕ} {V : Finset BWord} (hV : V ⊆ allWords H) :
    bmass (allWords H \ V) = 1 - bmass V := by
  rw [eq_sub_iff_add_eq, ← full_mass H]
  exact sum_sdiff (f := fun v : BWord => ((2 : ℝ) ^ v.length)⁻¹) hV

private noncomputable def headWindow (H w : ℕ) : Finset BWord :=
  (allWords H).filter (fun v => winLo H w ≤ ones v ∧ ones v ≤ winHi H w)

private theorem window_omitted {H : ℕ} (hH : 0 < H) (w : ℕ) :
    1 - bmass (headWindow H w) ≤ 2 * Real.exp (-2 * (w : ℝ) ^ 2 / H) := by
  by_cases hw : 2 * w ≤ H
  · exact one_sub_bmass_window_le hH hw
  have he : headWindow H w = allWords H := by
    ext v
    rw [headWindow, mem_filter]
    refine ⟨And.left, fun hv => ⟨hv, ?_⟩⟩
    have hv' := (ones_le_length v).trans_eq (mem_allWords.mp hv)
    unfold winLo winHi
    omega
  rw [he, full_mass, sub_self]
  positivity

/-- Cost of the discarded heads for any positive multiplier barrier. -/
theorem goodHeads_omitted_le {B : ℝ} {H : ℕ} (hB : 0 < B) (hH : 0 < H) (w : ℕ) :
    bmass (allWords H \ goodHeads B H w) ≤ 1 / B + 2 * Real.exp (-2 * (w : ℝ) ^ 2 / H) := by
  have hsafe : 1 - bmass (safeHeads B H) ≤ 1 / B := by
    rcases le_total 1 B with h | h
    · exact head_omitted_le H h
    exact (sub_le_self _ (sum_nonneg fun _ _ => by positivity)).trans ((one_le_div hB).mpr h)
  have hs : safeHeads B H ⊆ allWords H :=
    fun _ hv => mem_allWords.mpr (mem_safeHeads.mp hv).1
  have hw : headWindow H w ⊆ allWords H := filter_subset _ _
  refine le_trans ?_ (add_le_add hsafe (window_omitted hH w))
  rw [← complement_mass hs, ← complement_mass hw]
  unfold bmass
  rw [← sum_filter_add_sum_filter_not (allWords H \ goodHeads B H w)
    (fun v => v ∉ safeHeads B H)]
  apply add_le_add
  · refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
    intro v hv
    obtain ⟨hv, h⟩ := mem_filter.mp hv
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp hv).1, h⟩
  · refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
    intro v hv
    obtain ⟨hv, h⟩ := mem_filter.mp hv
    refine mem_sdiff.mpr ⟨(mem_sdiff.mp hv).1, fun ht => (mem_sdiff.mp hv).2 ?_⟩
    exact mem_filter.mpr ⟨not_not.mp h, (mem_filter.mp ht).2⟩

/-- The count-window tail costs at most another reciprocal barrier. -/
theorem goodHeads_omitted_log {B : ℝ} {H w : ℕ} (hB : 0 < B) (hH : 0 < H)
    (hw : Real.log (2 * B) * H ≤ 2 * (w : ℝ) ^ 2) :
    bmass (allWords H \ goodHeads B H w) ≤ 2 / B := by
  have he : -2 * (w : ℝ) ^ 2 / H ≤ -Real.log (2 * B) := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr hH)]
    linarith only [hw]
  have h := Real.exp_le_exp.mpr he
  rw [Real.exp_neg, Real.exp_log (by positivity)] at h
  refine (goodHeads_omitted_le hB hH w).trans
    ((add_le_add le_rfl (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2))).trans_eq ?_)
  field_simp
  ring

/-- The entry schedule uses an integer radius test and a dyadic barrier. -/
theorem goodHeads_omitted_dyadic_le {c H w : ℕ} (hH : 0 < H)
    (hw : 7 * (c + 1) * H ≤ 20 * w ^ 2) :
    bmass (allWords H \ goodHeads ((2 : ℝ) ^ c) H w) ≤ 2 / (2 : ℝ) ^ c := by
  apply goodHeads_omitted_log (by positivity) hH
  rw [← pow_succ', Real.log_pow, Nat.cast_succ]
  have h2 : Real.log 2 ≤ 0.7 := by linarith only [Real.log_two_lt_d9]
  have hR : 7 * ((c : ℝ) + 1) * H ≤ 20 * (w : ℝ) ^ 2 := by exact_mod_cast hw
  have hlog := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h2 (show 0 ≤ (c : ℝ) + 1 by positivity)) (Nat.cast_nonneg H)
  linarith only [hR, hlog]

namespace Entry

theorem Band.winLo_eq (b : Band) : winLo b.H b.w = b.dmin := by
  unfold winLo Band.dmin
  omega

theorem Band.winHi_eq (b : Band) : winHi b.H b.w = b.dmax := by
  unfold winHi Band.dmax
  omega

theorem Band.count_mem (b : Band) {B : ℝ} {v : BWord} (h : v ∈ goodHeads B b.H b.w) :
    ones v ∈ Icc b.dmin b.dmax := by
  rw [mem_Icc, ← b.winLo_eq, ← b.winHi_eq]
  exact (mem_goodHeads.mp h).2.2

theorem Band.Valid.head_omitted {x : Stage} {b : Band} (h : b.Valid x) :
    bmass (allWords b.H \ goodHeads ((2 : ℝ) ^ x.c) b.H b.w) ≤ 2 / (2 : ℝ) ^ x.c := by
  have hH := h.head_pos
  obtain ⟨_, _, _, _, _, hr, _⟩ := h
  exact goodHeads_omitted_dyadic_le hH hr.2.2

end Entry

end CollatzLocal.Five
end
