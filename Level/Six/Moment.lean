module

public import Level.Six.Defs
public import Level.Six.Pair

/-! # Binary bounds with seven marks per row and a variable gap above cost -/

@[expose] public section
namespace NineRoute

open Finset Real
open Route.Moment (Marks volume)

def Lower : Prop :=
  ∀ (m : ℕ) (X : Finset ℕ), X ⊆ range (2 ^ m) →
    ∀ (t : ℝ), 0 < t → ∀ (F : ℕ → ℝ), (∀ y < 2 ^ m, 0 ≤ F y) →
    (∀ x ∈ X, ∀ y < 2 ^ m, ∀ r ≤ m, Hit m r x y → exp (-t * r) ≤ F y) →
    volume m X ^ (4 / 5 : ℝ) * exp (-(m : ℝ) * t ^ 2 / 32) ≤
      (∑ y ∈ range (2 ^ m), F y) / 2 ^ m

def Upper : Prop :=
  ∀ (m : ℕ) (X : Finset ℕ) (t g B : ℝ), 0 < t → 0 ≤ g → 0 ≤ B → g / 7 < t →
    (∀ r ≤ m, volume m (dest m X r) ≤ B * exp (g * r / 7)) →
    ∃ F : ℕ → ℝ, (∀ y < 2 ^ m, 0 ≤ F y) ∧
      (∀ x ∈ X, ∀ y < 2 ^ m, ∀ r ≤ m, Hit m r x y → exp (-t * r) ≤ F y) ∧
      (∑ y ∈ range (2 ^ m), F y) / 2 ^ m ≤ B * exp ((g / 7) / (t - g / 7))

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
private theorem match_pair {t : ℝ} (ht : 0 < t)
    {b c : ℤ} (hb : Odd b) (hc : Odd c) (e : ℤ) (a U : ℕ → ℝ)
    (ha : ∀ i, 0 ≤ a i)
    (hf : ∀ i : ℕ, i < 2 → ∀ j : ℕ, j < 2 → (b * ((j : ℤ) - i) + e) % 2 = 0 → a i ≤ U j)
    (hg : ∀ i : ℕ, i < 2 → ∀ j : ℕ, j < 2 → (b * ((j : ℤ) - i) + e - c) % 2 = 0 →
      exp (-t) * a i ≤ U j) :
    ((a 0 ^ (5 / 4 : ℝ) + a 1 ^ (5 / 4 : ℝ)) / 2) ^ (4 / 5 : ℝ) * exp (-t ^ 2 / 32)
      ≤ (U 0 + U 1) / 2 := by
  obtain ⟨k, hk⟩ := hb
  obtain ⟨l, hl⟩ := hc
  by_cases he : e % 2 = 0
  · apply pair t (a 0) (a 1) (U 0) (U 1) ht (ha 0) (ha 1)
    · apply hf 0 (by decide) 0 (by decide)
      norm_num
      omega
    · apply hg 1 (by decide) 0 (by decide)
      norm_num
      omega
    · apply hf 1 (by decide) 1 (by decide)
      norm_num
      omega
    · apply hg 0 (by decide) 1 (by decide)
      norm_num
      omega
  · rw [add_comm (U 0)]
    apply pair t (a 0) (a 1) (U 1) (U 0) ht (ha 0) (ha 1)
    · apply hf 0 (by decide) 1 (by decide)
      norm_num
      omega
    · apply hg 1 (by decide) 1 (by decide)
      norm_num
      omega
    · apply hf 1 (by decide) 0 (by decide)
      norm_num
      omega
    · apply hg 0 (by decide) 0 (by decide)
      norm_num
      omega

private def Dominates (m : ℕ) (t : ℝ) (b e : ℤ) (c : ℕ → ℤ)
    (A : ℝ) (X : Finset ℕ) (F : ℕ → ℝ) : Prop :=
  ∀ x ∈ X, ∀ y : ℕ, y < 2 ^ m → ∀ j ≤ m, ∀ w : ℤ, Marks c m j w →
    w ≡ b * ((y : ℤ) - x) + e [ZMOD (2 : ℤ) ^ m] → A * exp (-t * j) ≤ F y

private def Estimate (m : ℕ) (t : ℝ) (b : ℤ) : Prop :=
  ∀ (e : ℤ) (c : ℕ → ℤ), (∀ i, Odd (c i)) → ∀ A : ℝ, 0 ≤ A →
    ∀ X : Finset ℕ, X ⊆ range (2 ^ m) → ∀ F : ℕ → ℝ, (∀ y < 2 ^ m, 0 ≤ F y) →
    Dominates m t b e c A X F →
    volume m X ^ (4 / 5 : ℝ) * (A * exp (-(m : ℝ) * t ^ 2 / 32)) ≤ avg m F

private theorem start_estimate (t : ℝ) (b : ℤ) : Estimate 0 t b := by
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
    simpa [volume, avg, Real.zero_rpow (by norm_num : (4 / 5 : ℝ) ≠ 0)] using hF 0 (by simp)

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

private theorem split_estimate {m : ℕ} {t : ℝ} {b : ℤ}
    (ht : 0 < t) (hb : Odd b) (ih : Estimate m t b) :
    Estimate (m + 1) t b := by
  intro e c hc A hA X hX F hF hm
  let C := A * exp (-(m : ℝ) * t ^ 2 / 32)
  let a := fun i => volume m (branch m X i) ^ (4 / 5 : ℝ) * C
  let U := fun j => avg m (fun y => F (2 * y + j))
  have hC : 0 ≤ C := mul_nonneg hA (exp_pos _).le
  have ha : ∀ i, 0 ≤ a i := fun i => mul_nonneg
    (Real.rpow_nonneg (by unfold volume; positivity) _) hC
  have aux : ((a 0 ^ (5 / 4 : ℝ) + a 1 ^ (5 / 4 : ℝ)) / 2) ^ (4 / 5 : ℝ) * exp (-t ^ 2 / 32)
      ≤ (U 0 + U 1) / 2 := by
    apply match_pair ht hb (hc 0) e a U ha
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
      a i ^ (5 / 4 : ℝ) = volume m (branch m X i) * C ^ (5 / 4 : ℝ) := by
    have hv : 0 ≤ volume m (branch m X i) := by unfold volume; positivity
    unfold a
    rw [Real.mul_rpow (by positivity) hC, ← Real.rpow_mul hv,
      show (4 / 5 : ℝ) * (5 / 4) = 1 by norm_num, Real.rpow_one]
  have hs : (a 0 ^ (5 / 4 : ℝ) + a 1 ^ (5 / 4 : ℝ)) / 2 =
      volume (m + 1) X * C ^ (5 / 4 : ℝ) := by
    rw [hsq, hsq, branch_vol hX]
    ring
  have hv : 0 ≤ volume (m + 1) X := by unfold volume; positivity
  rw [hs, Real.mul_rpow hv (by positivity), ← Real.rpow_mul hC,
    show (5 / 4 : ℝ) * (4 / 5) = 1 by norm_num, Real.rpow_one] at aux
  rw [avg_succ, show -((m + 1 : ℕ) : ℝ) * t ^ 2 / 32 =
    -(m : ℝ) * t ^ 2 / 32 + -t ^ 2 / 32 by push_cast; ring, exp_add]
  unfold C U at aux
  convert aux using 1
  ring

/-- Weighted binary estimate for the sequence of seven-coefficient blocks. -/
theorem lower : Lower := by
  intro m X hX t ht F hF hm
  have hb : Odd ((3 : ℤ) ^ 9) := Odd.pow (by decide)
  have hc : ∀ i, Odd (coeff i) := fun i => Odd.pow (by decide)
  have h : ∀ l, Estimate l t ((3 : ℤ) ^ 9) := by
    intro l
    induction l with
    | zero => exact start_estimate _ _
    | succ m ih => exact split_estimate ht hb ih
  have hh := h m 0 coeff hc 1 zero_le_one X hX F hF (by
    intro x hx y hy r hr w hw he
    rw [add_zero] at he
    rw [one_mul]
    exact hm x hx y hy r hr ⟨r, le_rfl, w, hw, he⟩)
  simpa only [one_mul, avg] using hh

/-- The cost of one layer plus the discounted tail fits in the same bound.
This form also covers zero growth without division by the growth rate. -/
private theorem layer_ratio {t u : ℝ} (hu : 0 ≤ u) (hs : u < t) :
    (1 - exp (-t)) + exp (u - t) * exp (u / (t - u)) ≤ exp (u / (t - u)) := by
  have ht : 0 < t - u := sub_pos.mpr hs
  have hz := (exp_pos (u - t)).le
  have h₁ : exp (u - t) - exp (-t) ≤ exp (u - t) * u := by
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-u)) hz
    rw [← Real.exp_add, show u - t + -u = -t by ring] at h
    linarith only [h]
  have h₂ : exp (u - t) * (t - u) ≤ 1 - exp (u - t) := by
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (t - u)) hz
    rw [← Real.exp_add, show u - t + (t - u) = 0 by ring, Real.exp_zero] at h
    linarith only [h]
  have h₃ : u ≤ u / (t - u) * (t - u) := by
    rw [div_mul_cancel₀ _ ht.ne']
  have h₄ : u / (t - u) ≤ exp (u / (t - u)) - 1 := by
    linarith only [Real.add_one_le_exp (u / (t - u))]
  have h₅ : 0 ≤ 1 - exp (u - t) :=
    (mul_nonneg hz ht.le).trans h₂
  have h : exp (u - t) - exp (-t) ≤ (1 - exp (u - t)) * (exp (u / (t - u)) - 1) := by
    calc
      _ ≤ exp (u - t) * u := h₁
      _ ≤ exp (u - t) * (u / (t - u) * (t - u)) := mul_le_mul_of_nonneg_left h₃ hz
      _ = exp (u - t) * (t - u) * (u / (t - u)) := by ring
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
    (hv : volume m (dest m X k) ≤ B * exp (g * k / 7)) :
    (∑ y ∈ range (2 ^ m), if y ∈ dest m X k then exp (-t * k) else 0) / 2 ^ m ≤
      B * exp ((g / 7 - t) * k) := by
  classical
  have hsub : dest m X k ⊆ range (2 ^ m) := filter_subset _ _
  have hf : (range (2 ^ m)).filter (fun y => y ∈ dest m X k) = dest m X k := by
    ext y
    rw [mem_filter]
    exact and_iff_right_of_imp (fun hy => hsub hy)
  rw [← sum_filter, hf, sum_const, nsmul_eq_mul]
  calc
    _ = volume m (dest m X k) * exp (-t * k) := by unfold volume; ring
    _ ≤ B * exp (g * k / 7) * exp (-t * k) :=
      mul_le_mul_of_nonneg_right hv (exp_pos _).le
    _ = _ := by rw [mul_assoc, ← Real.exp_add, show g * k / 7 + -t * k =
        (g / 7 - t) * k by ring]

/-- Start with the full terminal atom at m and add the discounted layers
in reverse order. The partial sum from k covers all hits of cost at least k. -/
theorem upper : Upper := by
  classical
  intro m X t g B ht hg hB hs hv
  let C := exp ((g / 7) / (t - g / 7))
  let W := fun k : ℕ => B * exp ((g / 7 - t) * k)
  let E := fun k y : ℕ => if y ∈ dest m X k then exp (-t * k) else 0
  have hgap := sub_pos.mpr hs
  have hc : 1 ≤ C := Real.one_le_exp_iff.2 (by positivity)
  have hr : (1 - exp (-t)) + exp (g / 7 - t) * C ≤ C := by
    exact layer_ratio (by positivity) hs
  have hw (k : ℕ) : 0 ≤ W k := mul_nonneg hB (exp_pos _).le
  have he (k y : ℕ) : 0 ≤ E k y := by
    dsimp [E]
    split <;> positivity
  have hmass (k : ℕ) (hk : k ≤ m) : (∑ y ∈ range (2 ^ m), E k y) / 2 ^ m ≤ W k :=
    layer_mass t k (hv k hk)
  have ha : 0 ≤ 1 - exp (-t) := sub_nonneg.2 (Real.exp_le_one_iff.2 (by linarith))
  let Good := fun k : ℕ => ∃ F : ℕ → ℝ, (∀ y, 0 ≤ F y) ∧
    (∀ r, k ≤ r → r ≤ m → ∀ y ∈ dest m X r, exp (-t * r) ≤ F y) ∧
    (∑ y ∈ range (2 ^ m), F y) / 2 ^ m ≤ W k * C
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
    · have hsuc : W (k + 1) = W k * exp (g / 7 - t) := by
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

end NineRoute
