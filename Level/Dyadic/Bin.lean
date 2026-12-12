module

public import Level.Dyadic.Core

/-!
# Concentration of the number of ones in a binary block

The horizontal slices of a binomial row are intervals. In each interval, one
residue class has at most the average number of points plus one. Summing over
the slices costs at most the central binomial coefficient.
-/

@[expose] public section
namespace CollatzLocal.Binary
open Finset CollatzPosDens.Level.FixedTime

/-- At least half the words have no more ones than zeros. -/
theorem bin_half (u : ℕ) : 2 ^ u ≤ 2 * #{w ∈ allWords u | 2 * ones w ≤ u} := by
  have h : #{w ∈ allWords u | ¬ 2 * ones w ≤ u} ≤
      #{w ∈ allWords u | 2 * ones w ≤ u} := by
    refine card_le_card_of_injOn (fun w => w.map not) ?_ ?_
    · intro w hw
      obtain ⟨hw, hgt⟩ := mem_filter.1 hw
      have hl := mem_allWords.1 hw
      have hf := ones_map_not w
      exact mem_filter.2 ⟨mem_allWords.2 (by simp [hl]), by
        change 2 * ones (w.map not) ≤ u
        omega⟩
    · intro v _ w _ he
      have he' : v.map not = w.map not := he
      simpa [List.map_map, Function.comp_def] using congrArg (List.map not) he'
  have hs := card_filter_add_card_filter_not (s := allWords u) (fun w => 2 * ones w ≤ u)
  rw [card_allWords] at hs
  omega

/-- Pascal's recursion for the number of words with a prescribed number of ones. -/
theorem bin_card (u j : ℕ) : #{w ∈ allWords u | ones w = j} = u.choose j := by
  induction u generalizing j with
  | zero =>
    rw [card_filter, allWords, sum_singleton]
    cases j <;> simp
  | succ u ih =>
    have hinj : Function.Injective (fun p : Bool × BWord => p.1 :: p.2) := by
      intro p q h
      simp only [List.cons.injEq] at h
      exact Prod.ext h.1 h.2
    simp only [card_filter] at ih ⊢
    rw [allWords, sum_image (fun p _ q _ h => hinj h), sum_product, Fintype.sum_bool]
    have ht (w : BWord) : ones (true :: w) = ones w + 1 := by simp [ones]
    have hf (w : BWord) : ones (false :: w) = ones w := by simp [ones]
    cases j with
    | zero => simp [ht, hf, ih]
    | succ j => simp only [ht, hf, Nat.add_one, Nat.succ.injEq, ih, Nat.choose_succ_succ]

private theorem bin_monotone {u i j : ℕ} (hij : i ≤ j) (hj : j ≤ u / 2) :
    u.choose i ≤ u.choose j := by
  induction hij using Nat.decreasingInduction with
  | self => rfl
  | of_succ k hk ih => exact (Nat.choose_le_succ_of_lt_half_left (hk.trans_le hj)).trans ih

private theorem bin_interval {u i j k t : ℕ} (hij : i ≤ j) (hjk : j ≤ k) (hk : k ≤ u)
    (hi : t < u.choose i) (hk' : t < u.choose k) : t < u.choose j := by
  by_cases hj : j ≤ u / 2
  · exact hi.trans_le (bin_monotone hij hj)
  · rw [← Nat.choose_symm hk] at hk'
    rw [← Nat.choose_symm (hjk.trans hk)]
    exact hk'.trans_le (bin_monotone (by omega) (by omega))

/-- Bound the count by the span of the quotients of the first and last hits. -/
private theorem bin_slice (u p a t : ℕ) :
    p * #{j ∈ (range (u + 1)).filter (fun j => j % p = a) | t < u.choose j} ≤
      #{j ∈ range (u + 1) | t < u.choose j} + p := by
  let T := ((range (u + 1)).filter (fun j => j % p = a)).filter (fun j => t < u.choose j)
  let S := (range (u + 1)).filter (fun j => t < u.choose j)
  change p * #T ≤ #S + p
  rcases T.eq_empty_or_nonempty with he | h
  · simp [he]
  let l := T.min' h
  let r := T.max' h
  have hm (j : ℕ) (hj : j ∈ T) : j ≤ u ∧ j % p = a ∧ t < u.choose j := by
    simp only [T, mem_filter, mem_range] at hj
    exact ⟨Nat.le_of_lt_succ hj.1.1, hj.1.2, hj.2⟩
  have hl := hm l (T.min'_mem h)
  have hr := hm r (T.max'_mem h)
  have hs : #(Icc l r) ≤ #S := by
    apply card_le_card
    intro j hj
    obtain ⟨hlj, hjr⟩ := mem_Icc.1 hj
    exact mem_filter.2 ⟨mem_range.2 (by omega),
      bin_interval hlj hjr hr.1 hl.2.2 hr.2.2⟩
  have ht : #T ≤ #(Icc (l / p) (r / p)) := by
    refine card_le_card_of_injOn (fun j => j / p) ?_ ?_
    · intro j hj
      exact mem_Icc.2 ⟨Nat.div_le_div_right (T.min'_le j hj),
        Nat.div_le_div_right (T.le_max' j hj)⟩
    · intro i hi j hj he
      change i / p = j / p at he
      have h1 := Nat.mod_add_div i p
      rw [(hm i hi).2.1, he] at h1
      have h2 := Nat.mod_add_div j p
      rw [(hm j hj).2.1] at h2
      exact h1.symm.trans h2
  rw [Nat.card_Icc] at hs ht
  have ht' := Nat.mul_le_mul_left p ht
  rw [Nat.mul_sub_left_distrib, Nat.mul_add, Nat.mul_one] at ht'
  have h1 := Nat.mod_add_div l p
  have h2 := Nat.mod_add_div r p
  rw [hl.2.1] at h1
  rw [hr.2.1] at h2
  omega

private theorem bin_layers (u : ℕ) (S : Finset ℕ) :
    (∑ t ∈ range (u.choose (u / 2)), #{j ∈ S | t < u.choose j}) =
      ∑ j ∈ S, u.choose j := by
  simp only [card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  have h : (range (u.choose (u / 2))).filter (fun t => t < u.choose j) =
      range (u.choose j) := by
    ext t
    simp only [mem_filter, mem_range]
    exact and_iff_right_of_imp fun ht => ht.trans_le (Nat.choose_le_middle j u)
  rw [← card_filter, h, card_range]

private theorem bin_discrepancy (u p a : ℕ) :
    p * #{w ∈ allWords u | ones w % p = a} ≤ 2 ^ u + p * u.choose (u / 2) := by
  let S := (range (u + 1)).filter (fun j => j % p = a)
  have hc : #{w ∈ allWords u | ones w % p = a} = ∑ j ∈ S, u.choose j := by
    simp_rw [← bin_card]
    rw [sum_card_fiberwise_eq_card_filter]
    apply congrArg Finset.card
    refine filter_congr fun w hw => ?_
    have h := (ones_le_length w).trans_eq (mem_allWords.1 hw)
    simp [S, Nat.lt_succ_of_le h]
  have hs := sum_le_sum (s := range (u.choose (u / 2))) (fun t _ => bin_slice u p a t)
  rw [← mul_sum, bin_layers, sum_add_distrib, bin_layers, Nat.sum_range_choose, sum_const,
    smul_eq_mul, card_range, Nat.mul_comm _ p] at hs
  rw [hc]
  exact hs

private theorem bin_next (n : ℕ) :
    (2 * (n + 1)).choose (n + 1) = 2 * (2 * n + 1).choose n := by
  rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, Nat.choose_succ_succ',
    Nat.choose_symm_half, two_mul ((2 * n + 1).choose n)]

/-- Squared central coefficient bound for the even rows. -/
private theorem bin_even (n : ℕ) :
    (2 * n + 1) * ((2 * n).choose n) ^ 2 ≤ (2 ^ (2 * n)) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : (n + 1) * (2 * (n + 1)).choose (n + 1) =
        2 * (2 * n + 1) * (2 * n).choose n := by
      rw [bin_next, ← Nat.choose_symm_half, mul_left_comm, Nat.mul_comm (n + 1),
        ← Nat.add_one_mul_choose_eq]
      exact (Nat.mul_assoc _ _ _).symm
    apply Nat.le_of_mul_le_mul_left _ (show 0 < (n + 1) ^ 2 by positivity)
    calc
      _ = (2 * (n + 1) + 1) * (2 * (2 * n + 1) * (2 * n).choose n) ^ 2 := by
        rw [← h]
        ring
      _ = (4 * ((2 * n + 1) * (2 * n + 3))) *
          ((2 * n + 1) * ((2 * n).choose n) ^ 2) := by ring
      _ ≤ (4 * (2 * (n + 1)) ^ 2) * (2 ^ (2 * n)) ^ 2 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (by nlinarith)) ih
      _ = _ := by
        rw [show 2 * (n + 1) = 2 * n + 2 by omega, pow_add]
        ring

private theorem bin_peak (u : ℕ) :
    (u + 1) * (u.choose (u / 2)) ^ 2 ≤ (2 ^ u) ^ 2 := by
  obtain ⟨n, hn | hn⟩ : ∃ n, u = 2 * n ∨ u = 2 * n + 1 := ⟨u / 2, by omega⟩
  · rw [hn, show 2 * n / 2 = n by omega]
    exact bin_even n
  · rw [hn, show (2 * n + 1) / 2 = n by omega]
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 4 by decide)
    have h := bin_even (n + 1)
    rw [bin_next] at h
    calc
      _ = (2 * n + 1 + 1) * (2 * (2 * n + 1).choose n) ^ 2 := by ring
      _ ≤ (2 * (n + 1) + 1) * (2 * (2 * n + 1).choose n) ^ 2 :=
        Nat.mul_le_mul_right _ (by omega)
      _ ≤ (2 ^ (2 * (n + 1))) ^ 2 := h
      _ = _ := by
        rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, pow_succ 2 (2 * n + 1)]
        ring

/-- The number of ones meets each class modulo `p` with probability at most
`1/p + 1/K` whenever `K² ≤ u`. -/
theorem bin_residue (u p a K : ℕ) (hp : 0 < p) (hk : 0 < K) (hu : K ^ 2 ≤ u) :
    ((#{w ∈ allWords u | ones w % p = a} : ℕ) : ℝ) ≤
      (2 : ℝ) ^ u * (1 / (p : ℝ) + 1 / (K : ℝ)) := by
  have hc : K * u.choose (u / 2) ≤ 2 ^ u := by
    apply (Nat.pow_le_pow_iff_left (show 2 ≠ (0 : ℕ) by decide)).1
    rw [mul_pow]
    exact (Nat.mul_le_mul_right _ (hu.trans (Nat.le_succ u))).trans (bin_peak u)
  have hd : (p : ℝ) * #{w ∈ allWords u | ones w % p = a} ≤
      2 ^ u + (p : ℝ) * u.choose (u / 2) := by exact_mod_cast bin_discrepancy u p a
  have hc' : (K : ℝ) * u.choose (u / 2) ≤ 2 ^ u := by exact_mod_cast hc
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hk' : (0 : ℝ) < K := by exact_mod_cast hk
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hd hk'.le, mul_le_mul_of_nonneg_left hc' hp'.le]

end CollatzLocal.Binary
end
