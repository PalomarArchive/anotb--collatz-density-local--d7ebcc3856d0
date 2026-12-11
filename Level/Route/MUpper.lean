module

public import Level.Route.MDefs

/-! # Upper mass bound for the truncated exponential weights -/

@[expose] public section

namespace Route.Moment
open Finset Real

/-- The cost of one layer plus the discounted tail fits in the same bound.
This form also covers zero growth without division by the growth rate. -/
private theorem layer_ratio {t u : ℝ} (ht : 0 < t) (hu : 0 ≤ u) (hs : 45 * u ≤ 44 * t) :
    (1 - exp (-t)) + exp (u - t) * exp (45 * u / t) ≤ exp (45 * u / t) := by
  have hz := (exp_pos (u - t)).le
  have h₁ : exp (u - t) - exp (-t) ≤ exp (u - t) * u := by
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-u)) hz
    rw [← Real.exp_add, show u - t + -u = -t by ring] at h
    linarith only [h]
  have h₂ : exp (u - t) * (t - u) ≤ 1 - exp (u - t) := by
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (t - u)) hz
    rw [← Real.exp_add, show u - t + (t - u) = 0 by ring, Real.exp_zero] at h
    linarith only [h]
  have h₃ : u ≤ 45 * u / t * (t - u) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ ht]
    linarith only [mul_le_mul_of_nonneg_left hs hu]
  have h₄ : 45 * u / t ≤ exp (45 * u / t) - 1 := by
    linarith only [Real.add_one_le_exp (45 * u / t)]
  have h₅ : 0 ≤ 1 - exp (u - t) :=
    (mul_nonneg hz (by linarith only [ht, hs] : 0 ≤ t - u)).trans h₂
  have h : exp (u - t) - exp (-t) ≤ (1 - exp (u - t)) * (exp (45 * u / t) - 1) := by
    calc
      _ ≤ exp (u - t) * u := h₁
      _ ≤ exp (u - t) * (45 * u / t * (t - u)) := mul_le_mul_of_nonneg_left h₃ hz
      _ = exp (u - t) * (t - u) * (45 * u / t) := by ring
      _ ≤ _ := mul_le_mul h₂ h₄ (by positivity) h₅
  linarith only [h]

private theorem dest_succ (m : ℕ) (X : Finset ℕ) (k : ℕ) :
    dest m X k ⊆ dest m X (k + 1) := by
  classical
  intro y hy
  unfold dest at hy ⊢
  obtain ⟨hy, x, hx, h⟩ := Finset.mem_filter.mp hy
  obtain ⟨j, hj, hw⟩ := h
  exact Finset.mem_filter.mpr ⟨hy, x, hx, j, Nat.le_succ_of_le hj, hw⟩

private theorem layer_mass {m : ℕ} {X : Finset ℕ} {g B : ℝ} (t : ℝ) (k : ℕ)
    (hv : volume m (dest m X k) ≤ B * exp (g * k / 60)) :
    (∑ y ∈ range (2^m), if y ∈ dest m X k then exp (-t * k) else 0) / 2^m ≤
      B * exp ((g / 60 - t) * k) := by
  classical
  have hsub : dest m X k ⊆ range (2^m) := filter_subset _ _
  have hf : (range (2^m)).filter (fun y => y ∈ dest m X k) = dest m X k := by
    ext y
    rw [mem_filter]
    exact and_iff_right_of_imp (fun hy => hsub hy)
  rw [← sum_filter, hf, sum_const, nsmul_eq_mul]
  calc
    _ = volume m (dest m X k) * exp (-t * k) := by unfold volume; ring
    _ ≤ B * exp (g * k / 60) * exp (-t * k) :=
      mul_le_mul_of_nonneg_right hv (exp_pos _).le
    _ = _ := by rw [mul_assoc, ← Real.exp_add, show g * k / 60 + -t * k =
        (g / 60 - t) * k by ring]

/-- Start with the full terminal atom at m and add the discounted layers
in reverse order. The partial sum from k covers all hits of cost at least k. -/
theorem upper : Upper := by
  classical
  intro m X t g B ht hg hB hs hv
  let C := exp (45 * g / (60 * t))
  let W := fun k : ℕ => B * exp ((g / 60 - t) * k)
  let E := fun k y : ℕ => if y ∈ dest m X k then exp (-t * k) else 0
  have hc : 1 ≤ C := Real.one_le_exp_iff.2 (by positivity)
  have hr : (1 - exp (-t)) + exp (g / 60 - t) * C ≤ C := by
    dsimp [C]
    rw [show 45 * g / (60 * t) = 45 * (g / 60) / t by ring]
    exact layer_ratio ht (by positivity) (by linarith only [hs])
  have hw (k : ℕ) : 0 ≤ W k := mul_nonneg hB (exp_pos _).le
  have he (k y : ℕ) : 0 ≤ E k y := by
    dsimp [E]
    split <;> positivity
  have hmass (k : ℕ) (hk : k ≤ m) : (∑ y ∈ range (2^m), E k y) / 2^m ≤ W k :=
    layer_mass t k (hv k hk)
  have ha : 0 ≤ 1 - exp (-t) := sub_nonneg.2 (Real.exp_le_one_iff.2 (by linarith))
  let Good := fun k : ℕ => ∃ F : ℕ → ℝ, (∀ y, 0 ≤ F y) ∧
    (∀ r, k ≤ r → r ≤ m → ∀ y ∈ dest m X r, exp (-t * r) ≤ F y) ∧
    (∑ y ∈ range (2^m), F y) / 2^m ≤ W k * C
  have hlast : Good m := by
    refine ⟨E m, he m, ?_, (hmass m le_rfl).trans (le_mul_of_one_le_right (hw m) hc)⟩
    intro r hr₁ hr₂ y hy
    obtain rfl := le_antisymm hr₁ hr₂
    simp only [E, ite_eq_left hy, le_refl]
  have hstep (k : ℕ) (hk : k < m) (ih : Good (k + 1)) : Good k := by
    obtain ⟨F, hF, hhit, hsum⟩ := ih
    refine ⟨fun y => F y + (1 - exp (-t)) * E k y,
      fun y => add_nonneg (hF y) (mul_nonneg ha (he k y)), ?_, ?_⟩
    · intro r hkr hrm y hy
      rcases hkr.eq_or_lt with h | h
      · subst r
        have hnext := hhit (k + 1) le_rfl hk y (dest_succ m X k hy)
        rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one, Real.exp_add] at hnext
        simp only [E, ite_eq_left hy]
        linarith only [hnext]
      · exact (hhit r h hrm y hy).trans (le_add_of_nonneg_right (mul_nonneg ha (he k y)))
    · have hsuc : W (k + 1) = W k * exp (g / 60 - t) := by
        dsimp [W]
        rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one, Real.exp_add, mul_assoc]
      rw [sum_add_distrib, ← mul_sum, add_div, mul_div_assoc]
      refine (add_le_add hsum (mul_le_mul_of_nonneg_left (hmass k hk.le) ha)).trans ?_
      rw [hsuc]
      linarith only [mul_le_mul_of_nonneg_left hr (hw k)]
  have hzero : Good 0 :=
    Nat.decreasingInduction (motive := fun k _ => Good k) hstep hlast (Nat.zero_le m)
  obtain ⟨F, hF, hhit, hsum⟩ := hzero
  refine ⟨F, fun y _ => hF y, ?_, ?_⟩
  · intro x hx y hy r hr h
    exact hhit r (Nat.zero_le r) hr y (mem_filter.2 ⟨mem_range.2 hy, x, hx, h⟩)
  · simpa only [W, C, Nat.cast_zero, mul_zero, Real.exp_zero, mul_one] using hsum

end Route.Moment
