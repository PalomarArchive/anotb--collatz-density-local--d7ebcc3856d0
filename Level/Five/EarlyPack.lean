module

public import Level.Five.FirstMass
public import Level.Five.EntryPrice
import Level.FixedTime.Rows

/-!
# Spacing and offsets through the change of schedule

A count error of R costs at most 2R+1 distinct slopes. At any
slope the last source in a progression contributes the endpoint
term 3^(Q+d)/2^S. The length checks leave forty bits for this term.
-/

@[expose] public section

namespace CollatzLocal.Five

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime
open CollatzPosDens.Level.FixedTime.Sched

theorem dyadic_margin {d s c : ℕ} (h : 1585 * d + 1000 * c ≤ 1000 * s) :
    (3 : ℝ) ^ d / 2 ^ s ≤ 1 / 2 ^ c := by
  have he : 1585 * (d : ℝ) + 1000 * c ≤ 1000 * s := by exact_mod_cast h
  have hp := mul_le_mul_of_nonneg_left L3_lt.le (Nat.cast_nonneg (α := ℝ) d)
  have hm := three_pow_mul_two_pow_le (F := d) (S := s) (c := c)
    (by linarith only [hp, he])
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact_mod_cast hm

theorem offset_increment {u v : BWord} {c : ℕ}
    (hs : 1585 * (ones u + v.length) + 1000 * c ≤ 1000 * (u.length + v.length)) :
    (boff (u ++ v) : ℝ) ≤ (boff u : ℝ) + 1 / 2 ^ c := by
  have hl : (boff v : ℝ) ≤ 3 ^ v.length / 2 ^ v.length := by
    have h := (Rat.cast_le (K := ℝ)).mpr (boff_le v)
    push_cast at h
    rw [← div_pow]
    exact h.trans (sub_le_self _ zero_le_one)
  rw [boff_append, Rat.cast_add, Rat.cast_mul]
  apply add_le_add_right
  refine (mul_le_mul_of_nonneg_left hl (Rat.cast_nonneg.mpr (bwt_pos u).le)).trans ?_
  unfold bwt
  push_cast
  rw [div_mul_div_comm, ← pow_add, ← pow_add]
  exact dyadic_margin hs

namespace Early

variable {x : Entry.Stage} {j : ℕ} {w : BWord}

theorem step_margin (hj : j < 95) {d : ℕ} (hd : 2 * d ≤ Entry.S j + 2 * Entry.R j) :
    1585 * (d + Entry.B j) + 1000 * 100 ≤ 1000 * (Entry.S j + Entry.B j) := by
  obtain ⟨x, _, rfl, ha, hv, _⟩ := Entry.schedule j hj
  obtain ⟨hs, hr, hb, _⟩ := ha
  obtain ⟨_, ht, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩ := hv
  omega

private theorem shape_aux {σ : Sched} (hi : Initial σ) (hs : σ = row5)
    (hj : j ≤ 95) (hw : w ∈ σ.fam j) :
    Entry.S j ≤ 2 * (ones w + Entry.R j) ∧
    2 * ones w ≤ Entry.S j + 2 * Entry.R j ∧
    (boff w : ℝ) ≤ 3 / 4 + (j : ℝ) / 2 ^ 100 := by
  induction j generalizing w with
  | zero =>
    obtain ⟨_, hlo, hhi, hb, _⟩ := hi.first_shape (w := w) hw
    rw [Entry.S, Entry.R]
    refine ⟨by omega, by omega, ?_⟩
    have h := (Rat.cast_le (K := ℝ)).mpr hb
    push_cast at h
    simpa only [Nat.cast_zero, zero_div, add_zero] using h
  | succ j ih =>
    simp only [fam, mem_image, mem_product] at hw
    obtain ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩ := hw
    change u ∈ σ.fam j at hu
    change v ∈ σ.blk (j + 1) at hv
    obtain ⟨hl, hh, he⟩ := ih (by omega) hu
    obtain ⟨hvl, hv1, hv2⟩ := mem_blk.mp hv
    simp only [dminB, dmaxB, winLo, winHi] at hv1 hv2 hvl
    rw [hs] at hv1 hv2 hvl
    rw [row5_block, row5_radius (by omega)] at hv1 hv2
    rw [row5_block] at hvl
    simp only [Entry.S_next, Entry.R_next, ones_append]
    refine ⟨by omega, by omega, ?_⟩
    have hi := step_margin (by omega : j < 95) hh
    have hu' := fam_length hu
    rw [hs, row5_length] at hu'
    rw [← hvl, ← hu'] at hi
    have he' := offset_increment (u := u) (v := v) (c := 100) hi
    rw [Nat.cast_succ]
    linarith only [he, he']

theorem family_shape (hj : j ≤ 95) (hw : w ∈ row5.fam j) :
    Entry.S j ≤ 2 * (ones w + Entry.R j) ∧
    2 * ones w ≤ Entry.S j + 2 * Entry.R j ∧
    (boff w : ℝ) ≤ 3 / 4 + (j : ℝ) / 2 ^ 100 :=
  shape_aux initial rfl hj hw

theorem offset (hj : j ≤ 95) (hw : w ∈ row5.fam j) :
    (boff w : ℝ) ≤ 0.7501 := by
  have h : (j : ℝ) ≤ 95 := by exact_mod_cast hj
  linarith only [(family_shape hj hw).2.2, h]

theorem pack (hv : x.Valid) {d : ℕ} (hd : 2 * d ≤ x.S + 2 * x.R) :
    (3 : ℝ) ^ (x.Q + d) / 2 ^ x.S ≤ 1 / 2 ^ 40 := by
  obtain ⟨_, ht, _, _, _, _, _, _, _, _, _, _, _, _, hp, _⟩ := hv
  apply dyadic_margin
  omega

end Early

end CollatzLocal.Five
end
