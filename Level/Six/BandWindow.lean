module

public import Level.Six.Collision
public import CollatzPosDens.Mixing.MxShHLower
public import CollatzPosDens.Mixing.MxShHUpper

/-!
# Fair-bit degree window at the lower gate

A strict window with real radius lets the excluded binomial sum use
the two-sided Hoeffding bound directly, with no rounding of the radius.
-/

@[expose] public section

open Finset

namespace CollatzPosDens.Band6

noncomputable def radius (b : ℕ) : ℝ := Real.sqrt (2 * b * Real.log b)

noncomputable def degrees (b : ℕ) : Finset ℕ :=
  (range (depth b + 1)).filter (fun d => |(d : ℝ) - depth b / 2| < radius b)

theorem depth_bounds {b : ℕ} (hb : 54000000 ≤ b) :
    79 / 50 * (b : ℝ) - 1 ≤ depth b ∧ (depth b : ℝ) ≤ 317 / 200 * b := by
  have hh := one_le_shHeight (n := b) (by omega)
  rw [depth, Nat.cast_sub hh, Nat.cast_one]
  constructor
  · linarith only [shHeight_lower b]
  · linarith only [shHeight_lt_linear b]

private theorem log_upper {b : ℕ} (hb : 54000000 ≤ b) :
    Real.log b ≤ (b : ℝ) / 1000000 := by
  have hm : (2 : ℝ) ^ 25 ≤ b := by exact_mod_cast (show 2 ^ 25 ≤ b by omega)
  have hb0 : (0 : ℝ) < b := by linarith
  have hl := Real.log_le_sub_one_of_pos
    (by positivity : 0 < (b : ℝ) / 2 ^ 25)
  rw [Real.log_div hb0.ne' (by positivity), Real.log_pow] at hl
  push_cast at hl
  linarith [log_two_bounds.2]

theorem radius_sq (b : ℕ) : radius b ^ 2 = 2 * b * Real.log b := by
  have := Real.log_natCast_nonneg b
  exact Real.sq_sqrt (by positivity)

theorem radius_small {b : ℕ} (hb : 54000000 ≤ b) :
    radius b ≤ 3 / 2000 * (b : ℝ) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [radius_sq]
  have h := mul_le_mul_of_nonneg_left (log_upper hb) (Nat.cast_nonneg (α := ℝ) b)
  nlinarith only [h, sq_nonneg (b : ℝ)]

theorem degree_bounds {b d : ℕ} (hb : 54000000 ≤ b) (hd : d ∈ degrees b) :
    1 ≤ d ∧ d < b ∧ 1000 * d ≤ 794 * b := by
  have hlo : (54000000 : ℝ) ≤ b := by exact_mod_cast hb
  obtain ⟨hl, hu⟩ := abs_lt.1 (mem_filter.1 hd).2
  obtain ⟨hL, hU⟩ := depth_bounds hb
  have hw := radius_small hb
  have h1 : (1 : ℝ) ≤ d := by linarith
  have h2 : (1000 : ℝ) * d ≤ 794 * b := by linarith
  have h2' : 1000 * d ≤ 794 * b := by exact_mod_cast h2
  exact ⟨by exact_mod_cast h1, by omega, h2'⟩

private theorem span {b : ℕ} (h : (degrees b).Nonempty) :
    (#(degrees b) : ℝ) ≤ 2 * radius b + 1 := by
  set S := degrees b
  let lo := S.min' h
  let hi := S.max' h
  have hlo : lo ∈ degrees b := S.min'_mem h
  have hhi : hi ∈ degrees b := S.max'_mem h
  have hsub : S ⊆ Icc lo hi := fun d hd => mem_Icc.2 ⟨min'_le _ _ hd, le_max' _ _ hd⟩
  have hc := card_le_card hsub
  rw [Nat.card_Icc] at hc
  have hc' : #S + lo ≤ hi + 1 := by
    have := (mem_Icc.1 (hsub hlo)).2
    omega
  have hcR : (#S : ℝ) + lo ≤ hi + 1 := by exact_mod_cast hc'
  have hl := (abs_lt.1 (mem_filter.1 hlo).2).1
  have hu := (abs_lt.1 (mem_filter.1 hhi).2).2
  linarith only [hcR, hl, hu]

theorem degrees_card {b : ℕ} (hb : 54000000 ≤ b) :
    (#(degrees b) : ℝ) ≤ 3 * Real.sqrt ((b : ℝ) * Real.log b) := by
  rcases (degrees b).eq_empty_or_nonempty with he | he
  · rw [he, card_empty, Nat.cast_zero]
    positivity
  have hl := log_lower hb
  have hb' : (54000000 : ℝ) ≤ b := by exact_mod_cast hb
  have hx : 0 ≤ (b : ℝ) * Real.log b := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have hs : 10 ≤ Real.sqrt ((b : ℝ) * Real.log b) := by
    rw [Real.le_sqrt (by norm_num) hx]
    nlinarith
  have hw : 2 * radius b ≤ 29 / 10 * Real.sqrt ((b : ℝ) * Real.log b) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, mul_pow, radius_sq, Real.sq_sqrt hx]
    nlinarith only [hx]
  linarith only [span he, hs, hw]

end CollatzPosDens.Band6
end
