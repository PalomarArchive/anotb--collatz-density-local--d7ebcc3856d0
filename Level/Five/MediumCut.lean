module

public import Level.Five.MediumCutSuffix

/-!
# The stop-or-continue bound for intermediate skips

Take the minimum at the first count. The charge for counts near
exhaustion can be summed on the full word regardless of that choice.
-/

@[expose] public section
namespace CollatzLocal.Five.Medium
open CollatzPosDens Marked

variable {s u k M r : ℕ} {A E : ℝ} {x : ResidueGroup s} {a : ℤ} {f : ℕ → ℂ} {P : ℝ}

private theorem main_term_nonneg (h : Kraw.IntermediateCut M r A E) (u k i : ℕ) :
    0 ≤ c u * Swap.t ^ i * min 1 (A + E * 3 ^ i / 2 ^ k) := by
  have hA : 0 ≤ A := (mul_nonneg
    (CrestCount.L_pos (M := M) (h := r + 1) (by simpa using h.ratio_lt)).le
    (Real.sqrt_nonneg _)).trans h.count
  have hE : 0 ≤ E := by
    refine le_trans ?_ h.error
    rw [Kraw.B_at_t]
    exact mul_nonneg (by norm_num) (sub_nonneg.mpr
      (pow_le_pow_left₀ (by norm_num) (by norm_num) _))
  unfold c b Swap.t
  exact mul_nonneg (by positivity) (le_min zero_le_one (by positivity))

/-- The retained first counts can choose either cut. Counts below the
threshold stop immediately. Counts near exhaustion are paid in full. -/
theorem count_price (h : Kraw.IntermediateCut M r A E) (hn : k + M = u + (r + 1))
    (hx : x = 2 ^ u * (a : ResidueGroup s)) (ha : Odd a) (hb : 2 ^ (u + 1) * |a| ≤ (3 : ℤ) ^ s)
    (hf : Bounded f) (hP : 0 ≤ P)
    (hreg : ∀ n j, 4 ≤ s - j → d u ≤ j → P * price s n j x f ≤ c u * Swap.t ^ j)
    (hearly : ∀ j, 4 ≤ s - j → j < d u → P * price s k j x f ≤ b ^ d u)
    (i : ℕ) (hi : i ≤ k) :
    P * price s k i x f ≤
      c u * Swap.t ^ i * min 1 (A + E * 3 ^ i / 2 ^ k) +
      P * avg M (fun l => if s ≤ i + l + 3 then 1 else 0) +
      b ^ d u * (if i < d u then 1 else 0) := by
  have hm := main_term_nonneg h u k i
  have ht : 0 ≤ P * avg M (fun l => if s ≤ i + l + 3 then 1 else 0) :=
    mul_nonneg hP (avg_nonneg fun _ _ => by split <;> norm_num)
  have hl : 0 ≤ b ^ d u * (if i < d u then 1 else 0) :=
    mul_nonneg (pow_nonneg (by norm_num [b]) _) (by split <;> norm_num)
  by_cases hs : 4 ≤ s - i
  · by_cases hd : i < d u
    · rw [ite_eq_left hd, mul_one]
      exact (hearly i hs hd).trans (le_add_of_nonneg_left (add_nonneg hm ht))
    refine le_trans ?_ (le_add_of_nonneg_right hl)
    rcases le_total 1 (A + E * 3 ^ i / 2 ^ k) with hstop | hcont
    · rw [min_eq_left hstop, mul_one]
      exact (hreg k i hs (le_of_not_gt hd)).trans (le_add_of_nonneg_right ht)
    · rw [min_eq_right hcont]
      exact suffix_price h hn hx ha hb hf hP (hreg _) hi (by omega) (le_of_not_gt hd)
  · refine le_trans (mul_le_mul_of_nonneg_left (hf.price_le_one ..) hP) ?_
    have he (l : ℕ) : s ≤ i + l + 3 := by omega
    simp only [ite_eq_left (he _), avg_const]
    exact (le_add_of_nonneg_left hm).trans (le_add_of_nonneg_right hl)

/-- The scalar cost includes a single binomial upper tail at length k + M. -/
theorem dft_le_cost (h : Kraw.IntermediateCut M r A E) (hn : k + M = u + (r + 1))
    (hx : x = 2 ^ u * (a : ResidueGroup s)) (ha : Odd a) (hb : 2 ^ (u + 1) * |a| ≤ (3 : ℤ) ^ s)
    (hf : Bounded f) (hP : 0 ≤ P)
    (hreg : ∀ n j, 4 ≤ s - j → d u ≤ j → P * price s n j x f ≤ c u * Swap.t ^ j)
    (hearly : ∀ j, 4 ≤ s - j → j < d u → P * price s k j x f ≤ b ^ d u) :
    P * ‖dft s x f‖ ≤ cost u k M s P A E := by
  have hd : ‖dft s x f‖ ≤ avg k (fun i => price s k i x f) := norm_dft_le s k x hf
  refine (mul_le_mul_of_nonneg_left hd hP).trans ?_
  rw [← avg_mul]
  refine (avg_mono (count_price h hn hx ha hb hf hP hreg hearly)).trans_eq ?_
  rw [avg_add, avg_add, avg_mul, avg_mul, avg_pair k M (fun j => if s ≤ j + 3 then 1 else 0)]
  rfl

end CollatzLocal.Five.Medium
end
