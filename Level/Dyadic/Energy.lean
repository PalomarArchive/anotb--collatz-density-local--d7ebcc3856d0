module

public import Level.Dyadic.Core

/-!
# Dyadic Parseval at fixed Hamming weight

The final bit is the parity of the numerator. Once this bit is known, its
contribution can be removed using the weight of the prefix. Thus equal
residues within a single weight class always come from equal words.
-/

@[expose] public section
namespace CollatzLocal.Binary
open Finset CollatzPosDens.Level.FixedTime ComplexConjugate

noncomputable def band (h j : ℕ) (x : ZMod (2 ^ h)) : ℂ :=
  ∑ w ∈ part h j, ZMod.stdAddChar (x * (num w : ZMod (2^h)))

private theorem num_snoc (w : BWord) (b : Bool) :
    num (w ++ [b]) = num w * 2 + if b then 3 ^ ones w else 0 := by
  induction w with
  | nil => cases b <;> simp [num]
  | cons a w ih =>
    cases a <;> cases b <;> simp [num, ih, ones, pow_succ] <;> ring

private theorem num_last (w : BWord) (b : Bool) :
    num (w ++ [b]) % 2 = if b then 1 else 0 := by
  have h3 : 3 ^ ones w % 2 = 1 := by rw [Nat.pow_mod]; simp
  cases b <;> simp [num_snoc, Nat.add_mod, h3]

theorem num_inj_of_modEq {u v : BWord} (hl : u.length = v.length) (ho : ones u = ones v)
    (hn : num u ≡ num v [MOD 2 ^ u.length]) : u = v := by
  induction u using List.reverseRecOn generalizing v with
  | nil => simpa [eq_comm] using hl
  | append_singleton w b ih =>
    rcases List.eq_nil_or_concat' v with rfl | ⟨z, c, rfl⟩
    · simp at hl
    simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at hl hn
    rw [pow_succ] at hn
    have hb := hn.of_dvd (dvd_mul_left 2 (2 ^ w.length))
    unfold Nat.ModEq at hb
    rw [num_last, num_last] at hb
    have hbc : b = c := by cases b <;> cases c <;> simp_all only [Bool.false_eq_true,
      ↓reduceIte, zero_ne_one, one_ne_zero]
    subst c
    rw [ones_append, ones_append, Nat.add_right_cancel_iff] at ho
    rw [num_snoc, num_snoc, ho] at hn
    have hwz := ih hl ho (Nat.ModEq.mul_right_cancel' (by decide : 2 ≠ 0)
      (Nat.ModEq.add_right_cancel' _ hn))
    rw [hwz]

theorem num_injOn_part (h j : ℕ) :
    Set.InjOn (fun w => (num w : ZMod (2 ^ h))) (part h j) := by
  intro u hu v hv he
  obtain ⟨hu, hju⟩ := mem_filter.mp hu
  obtain ⟨hv, hjv⟩ := mem_filter.mp hv
  have hlu := mem_allWords.mp hu
  apply num_inj_of_modEq (hlu.trans (mem_allWords.mp hv).symm) (hju.trans hjv.symm)
  rw [hlu]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp he

private theorem band_pair {m : ℕ} [NeZero m] (x a b : ZMod m) :
    ZMod.stdAddChar (x * a) * conj (ZMod.stdAddChar (x * b)) =
      ZMod.stdAddChar (x * (a - b)) := by
  rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul, mul_sub, sub_eq_add_neg]

theorem energy_part (h j : ℕ) :
    ∑ x : ZMod (2^h), ‖band h j x‖^2 = (2:ℝ)^h * (part h j).card := by
  apply Complex.ofReal_injective
  push_cast
  simp_rw [← Complex.mul_conj', band, map_sum, sum_mul_sum, band_pair]
  have hs : (2:ℂ)^h * (part h j).card = ∑ _w ∈ part h j, (2:ℂ)^h := by
    rw [sum_const, nsmul_eq_mul]
    ring
  rw [sum_comm, hs]
  refine sum_congr rfl fun w hw => ?_
  rw [sum_comm]
  simp_rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar _), sub_eq_zero]
  rw [sum_eq_single_of_mem w hw]
  · simp [ZMod.card]
  · intro v hv hne
    have hne' : (num w : ZMod (2^h)) ≠ num v := fun he =>
      hne (num_injOn_part h j hw hv he).symm
    simp [hne']

theorem energy (h : ℕ) :
    ∑ x : ZMod (2^h), ∑ j ∈ range (h+1), ‖band h j x‖^2 = (2:ℝ)^h * 2^h := by
  have hm : (allWords h : Set BWord).MapsTo ones (range (h+1)) := by
    intro w hw
    exact mem_range.mpr (Nat.lt_succ_of_le ((ones_le_length w).trans_eq (mem_allWords.mp hw)))
  have hc : ∑ j ∈ range (h+1), (part h j).card = 2^h :=
    (card_eq_sum_card_fiberwise hm).symm.trans (card_allWords h)
  rw [sum_comm]
  simp_rw [energy_part, ← mul_sum]
  congr 1
  exact_mod_cast hc

end CollatzLocal.Binary
end
