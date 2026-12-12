module

public import Level.Five.FirstSupport
import Level.FixedTime.Rows

/-!
# Upper bound for the charged mass

On every nonempty layer the affine spacing estimate with a constant test
gives an upper bound of three. There are fewer than 3,600 layers.
-/

@[expose] public section
namespace CollatzLocal.Five.Initial

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime
open CollatzPosDens.Level.FixedTime.Sched

variable {q : ℕ} {σ : Sched}

private theorem slope_one {d S : ℕ} (h : 1585 * d ≤ 1000 * S) :
    (3 : ℝ) ^ d / 2 ^ S ≤ 1 := by
  have he : 1585 * (d : ℝ) ≤ 1000 * S := by exact_mod_cast h
  have hp := mul_le_mul_of_nonneg_left L3_lt.le (Nat.cast_nonneg (α := ℝ) d)
  have hm := three_pow_mul_two_pow_le (F := d) (S := S) (c := 0)
    (by push_cast; linarith only [hp, he])
  rw [pow_zero, mul_one] at hm
  exact (div_le_one (by positivity)).mpr (by exact_mod_cast hm)

private theorem offset_step {u v : BWord} (hu : boff u ≤ 3 / 4)
    (hs : 1585 * (ones u + v.length) ≤ 1000 * (u.length + v.length)) :
    (boff (u ++ v) : ℝ) ≤ 2 := by
  have hl : (boff v : ℝ) ≤ 3 ^ v.length / 2 ^ v.length := by
    have h := (Rat.cast_le (K := ℝ)).mpr (boff_le v)
    push_cast at h
    rw [← div_pow]
    exact h.trans (sub_le_self _ zero_le_one)
  have hc : (bwt u : ℝ) * boff v ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left hl (Rat.cast_nonneg.mpr (bwt_pos u).le)).trans ?_
    unfold bwt
    push_cast
    rw [div_mul_div_comm, ← pow_add, ← pow_add]
    exact slope_one hs
  have hb := (Rat.cast_le (K := ℝ)).mpr hu
  push_cast at hb
  rw [boff_append, Rat.cast_add, Rat.cast_mul]
  linarith only [hb, hc]

theorem second_offset (hi : Initial σ) {w : BWord} (hw : w ∈ σ.fam 1) :
    (boff w : ℝ) ≤ 2 := by
  obtain ⟨u, hu, v, hv, rfl⟩ := second_split hw
  obtain ⟨hl, _, hc, hb, _⟩ := hi.first_shape hu
  have hv' := (hi.second_shape hv).1
  exact offset_step hb (by omega)

private theorem layer_le {V : Finset BWord} {t d S : ℕ} (ht : 1 ≤ t)
    (hV : ∀ w ∈ V, w.length = S ∧ ones w = d ∧ (boff w : ℝ) ≤ 2)
    (hs : 1585 * d ≤ 1000 * S) :
    ∑ w ∈ V, rawTerm t w ≤ 3 := by
  have h := class_sum_le (Q := 0) (S := S) (d := d) ht (A' := 2)
    (by norm_num) V hV (fun _ => 1)
  simp only [abs_one, mul_one, residueAvg_const, zero_add] at h
  exact h.trans (by linarith only [slope_one hs])

theorem second_bound (hi : Initial σ) {t : ℕ} (ht : 1 ≤ t) :
    ∑ w ∈ σ.fam 1, rawTerm t w ≤ 10800 := by
  rw [← sum_fiberwise_of_maps_to (s := σ.fam 1) (t := Icc 96200 99652) (g := ones)
    (fun _ hw => mem_Icc.mpr (hi.second_counts hw).2)]
  calc
    _ ≤ ∑ _d ∈ Icc (96200 : ℕ) 99652, (3 : ℝ) := by
      refine sum_le_sum fun d hd => layer_le (d := d) (S := 195852) ht ?_ ?_
      · intro w hw
        obtain ⟨hw, he⟩ := mem_filter.mp hw
        exact ⟨(hi.second_counts hw).1, he, hi.second_offset hw⟩
      · have := (mem_Icc.mp hd).2
        omega
    _ ≤ _ := by rw [sum_const, nsmul_eq_mul, Nat.card_Icc]; norm_num

theorem charge_upper (hi : Initial σ) (hq : 99652 ≤ q) (y : ResidueGroup q) :
    charge σ q y ≤ 10800 := by
  have hw : 0 ≤ 0.18 * groupMass q (σ.fam 0) y :=
    mul_nonneg (by norm_num) (groupMass_nonneg _ _)
  refine (sub_le_self _ hw).trans ?_
  let t := y.val + 3^q
  have ht : 1 ≤ t := by change 0 < y.val + 3 ^ q; positivity
  have hy : (t : ResidueGroup q) = y := by
    unfold t
    rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_self, add_zero]
  rw [← hy, groupMass_cast (fun _ hw => (hi.second_counts hw).2.2.trans hq)]
  exact hi.second_bound ht

theorem many (hi : Initial σ) (hq : 99652 ≤ q) :
    3 ^ q ≤ 2 ^ 30 *
      #{y : ResidueGroup q | residueReduction (by omega : 8 ≤ q) y = r6275 ∧
        0.62 ≤ charge σ q y} := by
  refine cylinder_count _ _ (hi.charge_mean hq) ?_ (hi.charge_upper hq)
  intro y hy
  rw [charge, hi.support hq y hy 1 le_rfl, hi.support hq y hy 0 (by decide), mul_zero, sub_zero]

end CollatzLocal.Five.Initial
end
