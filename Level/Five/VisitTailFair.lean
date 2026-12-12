module

public import Level.FixedTime.Count
import Level.Five.HeadCutDefs

/-!
# One-sided tails on a prefix of a finite fair stream

Fixed-length extensions preserve the fair mass of each event. Flipping
the bits converts the lower tail to the strict upper tail in Hoeffding's
bound.
-/

@[expose] public section

namespace CollatzLocal.Five

open Finset CollatzPosDens.Level.FixedTime

variable {N S d : ℕ} {x : ℝ}

theorem fair_take_mass (hNS : N ≤ S) (P : BWord → Prop) [DecidablePred P] :
    bmass ((allWords S).filter (fun w => P (w.take N))) =
      bmass ((allWords N).filter P) := by
  rw [← bmass_extend ((allWords N).filter P) (S - N)]
  congr 1
  ext w
  rw [mem_extend_iff (filter_subset P (allWords N)), Nat.add_sub_of_le hNS,
    mem_filter, mem_filter]
  refine ⟨fun h => ⟨h.1, ?_, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
  rw [mem_allWords, List.length_take, mem_allWords.mp h.1, min_eq_left hNS]

private theorem take_tail (hN : 1 ≤ N) (hNS : N ≤ S) (hx : 0 ≤ x)
    (P : BWord → Prop) [DecidablePred P] (f : BWord → BWord) (hf : Function.Injective f)
    (hp : ∀ v : BWord, v.length = N → P v →
      (f v).length = N ∧ (N : ℝ) / 2 + x < ones (f v)) :
    bmass ((allWords S).filter (fun w => P (w.take N))) ≤ Real.exp (-2 * x ^ 2 / N) := by
  have he : bmass ((allWords N).filter P) = ((allWords N).filter P).card / (2 : ℝ) ^ N := by
    rw [bmass, div_eq_mul_inv, ← nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl fun v hv => ?_
    rw [mem_allWords.mp (mem_filter.mp hv).1]
  have hc : ((allWords N).filter P).card ≤
      ((allWords N).filter (fun v => (N : ℝ) / 2 + x < ones v)).card := by
    refine card_le_card_of_injOn f ?_ hf.injOn
    intro v hv
    obtain ⟨hv, h⟩ := mem_filter.mp hv
    obtain ⟨hw, hu⟩ := hp v (mem_allWords.mp hv) h
    exact mem_filter.mpr ⟨mem_allWords.mpr hw, hu⟩
  rw [fair_take_mass hNS P, he, div_le_iff₀ (by positivity), mul_comm]
  exact (Nat.cast_le.mpr hc).trans (card_ones_gt_le hN hx)

/-- A strict lower count threshold may lie at the real deviation boundary. -/
theorem take_ones_lt_le (hN : 1 ≤ N) (hNS : N ≤ S) (hx : 0 ≤ x)
    (hd : (d : ℝ) + x ≤ (N : ℝ) / 2) :
    bmass ((allWords S).filter (fun w => ones (w.take N) < d)) ≤
      Real.exp (-2 * x ^ 2 / N) := by
  refine take_tail hN hNS hx (fun v => ones v < d) (List.map not) ?_ ?_
  · intro a b h
    have he := congrArg (List.map not) h
    simpa [List.map_map, Function.comp_def] using he
  intro v hv h
  refine ⟨by simp [hv], ?_⟩
  have he : (ones (v.map not) : ℝ) + ones v = N := by
    exact_mod_cast (ones_map_not v).trans hv
  linarith only [he, hd, (Nat.cast_lt.mpr h : (ones v : ℝ) < d)]

/-- A weak upper count threshold requires a strict real deviation. -/
theorem take_ones_ge_le (hN : 1 ≤ N) (hNS : N ≤ S) (hx : 0 ≤ x)
    (hd : (N : ℝ) / 2 + x < d) :
    bmass ((allWords S).filter (fun w => d ≤ ones (w.take N))) ≤
      Real.exp (-2 * x ^ 2 / N) := by
  refine take_tail hN hNS hx (fun v => d ≤ ones v) id Function.injective_id ?_
  exact fun _ hv h => ⟨hv, hd.trans_le (Nat.cast_le.mpr h)⟩

end CollatzLocal.Five
end
