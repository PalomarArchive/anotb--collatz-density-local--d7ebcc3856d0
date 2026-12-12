module

public import Level.Five.PrefixCrestLive
public import Level.Five.KrawErrorTable
public import Level.Five.MediumPriceDefs

/-!
# Continuing a marked coefficient past an intermediate prefix

Choose any prefix with the given count. The prefix phase has norm one,
and its effect on the dyadic frequency is a unit. A suffix count which
leaves fewer than four ones is paid at full cost.
-/

@[expose] public section
namespace CollatzLocal.Five.Medium
open Finset CollatzPosDens CollatzPosDens.Level.FixedTime CollatzLocal.Binary Marked

theorem suffix_price {s u k M r i : ℕ} {A E : ℝ}
    (h : Kraw.IntermediateCut M r A E) (hn : k + M = u + (r + 1))
    {x : ResidueGroup s} {a : ℤ} (hx : x = 2 ^ u * (a : ResidueGroup s))
    (ha : Odd a) (hb : 2 ^ (u + 1) * |a| ≤ (3 : ℤ) ^ s)
    {f : ℕ → ℂ} (hf : Bounded f) {P : ℝ} (hP : 0 ≤ P)
    (hreg : ∀ j, 4 ≤ s - j → d u ≤ j → P * price s (k + M) j x f ≤ c u * Swap.t ^ j)
    (hi : i ≤ k) (hlive : i < s) (hd : d u ≤ i) :
    P * price s k i x f ≤ c u * Swap.t ^ i * (A + E * 3 ^ i / 2 ^ k) +
      P * avg M (fun l => if s ≤ i + l + 3 then 1 else 0) := by
  obtain ⟨w, hw⟩ : (part k i).Nonempty := card_pos.mp (by
    rw [part, bin_card]
    exact Nat.choose_pos hi)
  obtain ⟨hw, he⟩ := mem_filter.mp hw
  have hw' := mem_allWords.mp hw
  subst i
  let T : Set ℕ := {l | ones w + l + 3 < s}
  have hT (l : ℕ) (_hl : l ≤ M) (hlT : l ∈ T) : ones w + l < s := by
    change ones w + l + 3 < s at hlT
    omega
  have hM : r + 1 ≤ M := by have := h.ratio_lt; omega
  let off (l : ℕ) : ℝ := P * (if s ≤ ones w + l + 3 then 1 else 0)
  have hoff (l : ℕ) (_hl : l ≤ M) : 0 ≤ off l := by unfold off; split <;> positivity
  have hbad (l : ℕ) (_hl : l ≤ M) (hlT : l ∉ T) :
      P * price s (k + M) (ones w + l) x f ≤ off l := by
    change ¬ones w + l + 3 < s at hlT
    unfold off
    rw [ite_eq_left (le_of_not_gt hlT)]
    exact mul_le_mul_of_nonneg_left (hf.price_le_one ..) hP
  rw [price, ite_eq_left hlive, ← avg_mul]
  refine (retained_suffix hn hM hx hf hP hw' hT off hoff hbad).trans (add_le_add ?_ le_rfl)
  have hc : 0 ≤ c u := by unfold c b Swap.t; positivity
  have hu := (freq_unit s (r + 1) ha).mul ((Kraw.three_unit _).pow (ones w))
  refine (h.suffix hu (angle_le hb) hc w (Kraw.indicator_bound
    (W := fun l => c u * (41 / 40) ^ (ones w + l))
    (fun _ _ => mul_nonneg hc (pow_nonneg (by norm_num) _)) ?_)).trans_eq ?_
  · intro l hl hlT
    rw [norm_scaled (hT l hl hlT) _ _ _ hP]
    change ones w + l + 3 < s at hlT
    exact hreg _ (by omega) (by omega)
  · rw [hw', Swap.t]

end CollatzLocal.Five.Medium
end
