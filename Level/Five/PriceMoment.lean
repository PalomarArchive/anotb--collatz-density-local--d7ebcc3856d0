module

public import Level.Five.PricePair
public import Level.Five.BlockDefs

/-!
# Weighted marks at arbitrary inverse exponent

At each bit the odd multiplier pairs each input branch with a free
output branch and a marked one. The induction keeps an arbitrary
additive offset and arbitrary odd coefficients so the remaining move
after a bit is again covered by the same estimate.
-/

@[expose] public section

namespace FourRoute

open Finset Real
open Route.Moment (Marks volume)

private theorem no_mark {c : ℕ → ℤ} {m j : ℕ} {w : ℤ} (hw : Marks c m j w) :
    Marks c (m + 1) j (2 * w) := by
  obtain ⟨f, hf, hlt, rfl⟩ := hw
  refine ⟨fun i => f i + 1, fun i hi => Nat.succ_lt_succ (hf i hi),
    fun i k hik hk => Nat.succ_lt_succ (hlt i k hik hk), ?_⟩
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  rw [pow_succ]
  ring

private theorem first_mark {c : ℕ → ℤ} {m j : ℕ} {w : ℤ}
    (hw : Marks (fun i => c (i + 1)) m j w) :
    Marks c (m + 1) (j + 1) (c 0 + 2 * w) := by
  obtain ⟨f, hf, hlt, rfl⟩ := hw
  let g : ℕ → ℕ
    | 0 => 0
    | i + 1 => f i + 1
  refine ⟨g, ?_, ?_, ?_⟩
  · rintro (_ | i) hi
    · exact Nat.zero_lt_succ _
    · exact Nat.succ_lt_succ (hf i (Nat.lt_of_succ_lt_succ hi))
  · rintro (_ | i) (_ | k) hik hk
    · omega
    · exact Nat.zero_lt_succ _
    · omega
    · exact Nat.succ_lt_succ (hlt i k (Nat.lt_of_succ_lt_succ hik)
        (Nat.lt_of_succ_lt_succ hk))
  · rw [sum_range_succ', mul_sum, add_comm (c 0), show g 0 = 0 by rfl, pow_zero, mul_one]
    congr 1
    apply sum_congr rfl
    intro i _
    change 2 * (c (i + 1) * 2 ^ f i) = c (i + 1) * 2 ^ (f i + 1)
    rw [pow_succ]
    ring

private theorem lift_move {m x y i j : ℕ} {b e r d w : ℤ}
    (hd : b * ((j : ℤ) - i) + e = r + 2 * d)
    (hw : w ≡ b * ((y : ℤ) - x) + d [ZMOD (2 : ℤ) ^ m]) :
    r + 2 * w ≡ b * (((2 * y + j : ℕ) : ℤ) - ((2 * x + i : ℕ) : ℤ)) + e
      [ZMOD (2 : ℤ) ^ (m + 1)] := by
  rw [pow_succ', show b * (((2 * y + j : ℕ) : ℤ) - ((2 * x + i : ℕ) : ℤ)) + e =
    r + 2 * (b * ((y : ℤ) - x) + d) by push_cast; linear_combination hd]
  exact (hw.mul_left' (c := 2)).add_left r

private theorem binary_sum (k : ℕ) (F : ℕ → ℝ) :
    (∑ y ∈ range (k * 2), F y) =
      (∑ y ∈ range k, F (2 * y + 0)) + ∑ y ∈ range k, F (2 * y + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show (k + 1) * 2 = k * 2 + 1 + 1 by omega,
      sum_range_succ F, sum_range_succ F, ih, sum_range_succ _ k, sum_range_succ _ k,
      Nat.mul_comm k 2]
    simp only [Nat.add_zero]
    ring

private def branch (m : ℕ) (X : Finset ℕ) (i : ℕ) : Finset ℕ :=
  (range (2 ^ m)).filter fun x => 2 * x + i ∈ X

private noncomputable def avg (m : ℕ) (F : ℕ → ℝ) : ℝ :=
  (∑ y ∈ range (2 ^ m), F y) / 2 ^ m

private theorem avg_succ (m : ℕ) (F : ℕ → ℝ) :
    avg (m + 1) F = (avg m (fun y => F (2 * y + 0)) + avg m (fun y => F (2 * y + 1))) / 2 := by
  unfold avg
  rw [pow_succ, binary_sum, pow_succ, ← add_div, div_div]

private theorem branch_vol {m : ℕ} {X : Finset ℕ} (hX : X ⊆ range (2 ^ (m + 1))) :
    volume (m + 1) X = (volume m (branch m X 0) + volume m (branch m X 1)) / 2 := by
  have h := binary_sum (2 ^ m) (fun i => if i ∈ X then 1 else (0 : ℝ))
  have hf : (range (2 ^ (m + 1))).filter (fun i => i ∈ X) = X := by
    ext i
    rw [mem_filter]
    exact ⟨And.right, fun hi => ⟨hX hi, hi⟩⟩
  rw [← pow_succ] at h
  simp only [sum_boole, hf] at h
  unfold volume branch
  rw [h, pow_succ, ← add_div, div_div]

/-- The offset decides which of the two output branches is the free one. -/
private theorem match_pair {ρ t : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ < 1) (ht : 0 ≤ t)
    {b c : ℤ} (hb : Odd b) (hc : Odd c) (e : ℤ) (a U : ℕ → ℝ)
    (ha : ∀ i, 0 ≤ a i)
    (hf : ∀ i : ℕ, i < 2 → ∀ j : ℕ, j < 2 → (b * ((j : ℤ) - i) + e) % 2 = 0 → a i ≤ U j)
    (hg : ∀ i : ℕ, i < 2 → ∀ j : ℕ, j < 2 → (b * ((j : ℤ) - i) + e - c) % 2 = 0 →
      exp (-t) * a i ≤ U j) :
    ((a 0 ^ (1 / ρ) + a 1 ^ (1 / ρ)) / 2) ^ ρ * exp (-((1 - ρ) * t ^ 2 / (8 * ρ)))
      ≤ (U 0 + U 1) / 2 := by
  obtain ⟨k, hk⟩ := hb
  obtain ⟨l, hl⟩ := hc
  by_cases he : e % 2 = 0
  · apply price_pair ρ t (a 0) (a 1) (U 0) (U 1) hρ hρ₁ ht (ha 0) (ha 1)
    · apply hf 0 (by norm_num) 0 (by norm_num)
      norm_num
      omega
    · apply hg 1 (by norm_num) 0 (by norm_num)
      norm_num
      omega
    · apply hf 1 (by norm_num) 1 (by norm_num)
      norm_num
      omega
    · apply hg 0 (by norm_num) 1 (by norm_num)
      norm_num
      omega
  · rw [add_comm (U 0)]
    apply price_pair ρ t (a 0) (a 1) (U 1) (U 0) hρ hρ₁ ht (ha 0) (ha 1)
    · apply hf 0 (by norm_num) 1 (by norm_num)
      norm_num
      omega
    · apply hg 1 (by norm_num) 1 (by norm_num)
      norm_num
      omega
    · apply hf 1 (by norm_num) 0 (by norm_num)
      norm_num
      omega
    · apply hg 0 (by norm_num) 0 (by norm_num)
      norm_num
      omega

private def Dominates (m : ℕ) (t : ℝ) (b e : ℤ) (c : ℕ → ℤ)
    (A : ℝ) (X : Finset ℕ) (F : ℕ → ℝ) : Prop :=
  ∀ x ∈ X, ∀ y : ℕ, y < 2 ^ m → ∀ j ≤ m, ∀ w : ℤ, Marks c m j w →
    w ≡ b * ((y : ℤ) - x) + e [ZMOD (2 : ℤ) ^ m] → A * exp (-t * j) ≤ F y

private def Estimate (m : ℕ) (ρ t : ℝ) (b : ℤ) : Prop :=
  ∀ (e : ℤ) (c : ℕ → ℤ), (∀ i, Odd (c i)) → ∀ A : ℝ, 0 ≤ A →
    ∀ X : Finset ℕ, X ⊆ range (2 ^ m) → ∀ F : ℕ → ℝ, (∀ y < 2 ^ m, 0 ≤ F y) →
    Dominates m t b e c A X F →
    volume m X ^ ρ * (A * exp (-((1 - ρ) * m * t ^ 2 / (8 * ρ)))) ≤ avg m F

private theorem start_estimate {ρ : ℝ} (hρ : 0 < ρ) (t : ℝ) (b : ℤ) : Estimate 0 ρ t b := by
  intro e c _ A _ X hX F hF hm
  by_cases hn : X.Nonempty
  · obtain ⟨x, hx⟩ := hn
    have hs : X = {0} := by
      have hx' : x = 0 := by simpa using hX hx
      subst x
      ext i
      rw [mem_singleton]
      exact ⟨fun hi => by simpa using hX hi, fun hi => hi.symm ▸ hx⟩
    have h0 : Marks c 0 0 0 := ⟨fun _ => 0, by simp⟩
    have hh := hm _ hx 0 (by simp) 0 le_rfl 0 h0 (by simp [Int.ModEq])
    simpa [volume, avg, hs] using hh
  · rw [not_nonempty_iff_eq_empty.mp hn]
    simpa [volume, avg, Real.zero_rpow hρ.ne'] using hF 0 (by simp)

private theorem bit_lt {m y j : ℕ} (hy : y < 2 ^ m) (hj : j < 2) :
    2 * y + j < 2 ^ (m + 1) := by
  rw [pow_succ]
  omega

private theorem descend_free {m : ℕ} {t A : ℝ} {b e : ℤ} {c : ℕ → ℤ}
    {X : Finset ℕ} {F : ℕ → ℝ} (hm : Dominates (m + 1) t b e c A X F)
    {i j : ℕ} (hj : j < 2) {d : ℤ} (hd : b * ((j : ℤ) - i) + e = 2 * d) :
    Dominates m t b d c A (branch m X i) (fun y => F (2 * y + j)) := by
  intro x hx y hy r hr w hw he
  have hg := lift_move (r := 0) (hd.trans (zero_add _).symm) he
  rw [zero_add] at hg
  exact hm _ (mem_filter.mp hx).2 _ (bit_lt hy hj) r (by omega) _ (no_mark hw) hg

private theorem descend_paid {m : ℕ} {t A : ℝ} {b e : ℤ} {c : ℕ → ℤ}
    {X : Finset ℕ} {F : ℕ → ℝ} (hm : Dominates (m + 1) t b e c A X F)
    {i j : ℕ} (hj : j < 2) {d : ℤ} (hd : b * ((j : ℤ) - i) + e = c 0 + 2 * d) :
    Dominates m t b d (fun k => c (k + 1)) (A * exp (-t)) (branch m X i)
      (fun y => F (2 * y + j)) := by
  intro x hx y hy r hr w hw he
  have hh := hm _ (mem_filter.mp hx).2 _ (bit_lt hy hj) (r + 1) (by omega) _
    (first_mark hw) (lift_move hd he)
  rw [show -t * ((r + 1 : ℕ) : ℝ) = -t + -t * r by push_cast; ring, exp_add, ← mul_assoc] at hh
  exact hh

private theorem split_estimate {m : ℕ} {ρ t : ℝ} {b : ℤ}
    (hρ : 0 < ρ) (hρ₁ : ρ < 1) (ht : 0 ≤ t) (hb : Odd b) (ih : Estimate m ρ t b) :
    Estimate (m + 1) ρ t b := by
  intro e c hc A hA X hX F hF hm
  let C := A * exp (-((1 - ρ) * m * t ^ 2 / (8 * ρ)))
  let a := fun i => volume m (branch m X i) ^ ρ * C
  let U := fun j => avg m (fun y => F (2 * y + j))
  have hC : 0 ≤ C := mul_nonneg hA (exp_pos _).le
  have ha : ∀ i, 0 ≤ a i := fun i => mul_nonneg
    (Real.rpow_nonneg (by unfold volume; positivity) _) hC
  have aux : ((a 0 ^ (1 / ρ) + a 1 ^ (1 / ρ)) / 2) ^ ρ * exp (-((1 - ρ) * t ^ 2 / (8 * ρ)))
      ≤ (U 0 + U 1) / 2 := by
    apply match_pair hρ hρ₁ ht hb (hc 0) e a U ha
    · intro i _ j hj h
      let d := (b * ((j : ℤ) - i) + e) / 2
      have hd : b * ((j : ℤ) - i) + e = 2 * d := by unfold d; omega
      exact ih d c hc A hA (branch m X i) (filter_subset _ _) _
        (fun y hy => hF _ (bit_lt hy hj)) (descend_free hm hj hd)
    · intro i _ j hj h
      let d := (b * ((j : ℤ) - i) + e - c 0) / 2
      have hd : b * ((j : ℤ) - i) + e = c 0 + 2 * d := by unfold d; omega
      have hh := ih d (fun k => c (k + 1)) (fun k => hc (k + 1)) (A * exp (-t))
        (mul_nonneg hA (exp_pos _).le) (branch m X i) (filter_subset _ _)
        (fun y => F (2 * y + j)) (fun y hy => hF _ (bit_lt hy hj)) (descend_paid hm hj hd)
      unfold U a C
      convert hh using 1
      ring
  have hsq (i : ℕ) :
      a i ^ (1 / ρ) = volume m (branch m X i) * C ^ (1 / ρ) := by
    have hv : 0 ≤ volume m (branch m X i) := by unfold volume; positivity
    unfold a
    rw [Real.mul_rpow (by positivity) hC, ← Real.rpow_mul hv,
      show ρ * (1 / ρ) = 1 by field_simp, Real.rpow_one]
  have hs : (a 0 ^ (1 / ρ) + a 1 ^ (1 / ρ)) / 2 =
      volume (m + 1) X * C ^ (1 / ρ) := by
    rw [hsq, hsq, branch_vol hX]
    ring
  have hv : 0 ≤ volume (m + 1) X := by unfold volume; positivity
  rw [hs, Real.mul_rpow hv (by positivity), ← Real.rpow_mul hC,
    show (1 / ρ) * ρ = 1 by field_simp, Real.rpow_one] at aux
  rw [avg_succ, show -((1 - ρ) * ((m + 1 : ℕ) : ℝ) * t ^ 2 / (8 * ρ)) =
    -((1 - ρ) * m * t ^ 2 / (8 * ρ)) + -((1 - ρ) * t ^ 2 / (8 * ρ)) by push_cast; ring, exp_add]
  unfold C U at aux
  convert aux using 1
  ring

/-- The binary induction with an arbitrary odd multiplier and an arbitrary
integer offset. Every nonnegative output weight bounded below on the marked
moves has the stated mean, including when the input is empty. -/
theorem price_lower_general {m : ℕ} {X : Finset ℕ} {ρ t : ℝ} {b e : ℤ}
    {c : ℕ → ℤ} {F : ℕ → ℝ} (hX : X ⊆ range (2 ^ m))
    (hρ : 0 < ρ) (hρ₁ : ρ < 1) (ht : 0 ≤ t) (hb : Odd b) (hc : ∀ i, Odd (c i))
    (hF : ∀ y < 2 ^ m, 0 ≤ F y)
    (hm : ∀ x ∈ X, ∀ y : ℕ, y < 2 ^ m → ∀ j ≤ m, ∀ w : ℤ, Marks c m j w →
      w ≡ b * ((y : ℤ) - x) + e [ZMOD (2 : ℤ) ^ m] → exp (-t * j) ≤ F y) :
    volume m X ^ ρ * exp (-((1 - ρ) * m * t ^ 2 / (8 * ρ))) ≤
      (∑ y ∈ range (2 ^ m), F y) / 2 ^ m := by
  have h : ∀ l, Estimate l ρ t b := by
    intro l
    induction l with
    | zero => exact start_estimate hρ _ _
    | succ l ih => exact split_estimate hρ hρ₁ ht hb ih
  have hh := h m e c hc 1 zero_le_one X hX F hF (by
    intro x hx y hy j hj w hw he
    rw [one_mul]
    exact hm x hx y hy j hj w hw he)
  simpa only [one_mul, avg] using hh

/-- The three marks in each row have coefficients 27, 9 and 3.
The multiplier in the congruence is the negative of the block modulus. -/
theorem price_lower {m : ℕ} {X : Finset ℕ} {ρ t : ℝ} {F : ℕ → ℝ}
    (hX : X ⊆ range (2 ^ m)) (hρ : 0 < ρ) (hρ₁ : ρ < 1) (ht : 0 ≤ t)
    (hF : ∀ y < 2 ^ m, 0 ≤ F y)
    (hm : ∀ x ∈ X, ∀ y : ℕ, y < 2 ^ m → ∀ j ≤ m, ∀ w : ℤ, Marks coeff m j w →
      w ≡ -243 * ((y : ℤ) - x) [ZMOD (2 : ℤ) ^ m] → exp (-t * j) ≤ F y) :
    volume m X ^ ρ * exp (-((1 - ρ) * m * t ^ 2 / (8 * ρ))) ≤
      (∑ y ∈ range (2 ^ m), F y) / 2 ^ m := by
  have hb : Odd (-243 : ℤ) := ⟨-122, by norm_num⟩
  have hc : ∀ i, Odd (coeff i) := fun _ => Odd.pow (show Odd (3 : ℤ) from ⟨1, by norm_num⟩)
  apply price_lower_general (e := 0) hX hρ hρ₁ ht hb hc hF
  simpa only [add_zero] using hm

end FourRoute
end
