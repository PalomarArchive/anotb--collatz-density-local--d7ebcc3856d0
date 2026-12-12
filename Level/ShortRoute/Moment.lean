module

public import Level.ShortRoute.Defs

/-! # Weighted binary moments and the drop in the logarithmic potential -/

@[expose] public section
namespace ShortRoute

open Finset
open scoped Pointwise
open Route (P w width bits fiber fiber_compl loss)
open Route.Moment (Marks pt lifts volume)
open Real

private def PairBound : Prop :=
  ∀ (t a b U V : ℝ), 0 < t → 0 ≤ a → 0 ≤ b → a ≤ U →
    exp (-t) * b ≤ U → b ≤ V → exp (-t) * a ≤ V →
    sqrt ((a ^ 2 + b ^ 2) / 2) * exp (-t ^ 2 / 8) ≤ (U + V) / 2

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
private theorem match_pair (hp : PairBound) {t : ℝ} (ht : 0 < t)
    {b c : ℤ} (hb : Odd b) (hc : Odd c) (e : ℤ) (a U : ℕ → ℝ)
    (ha : ∀ i, 0 ≤ a i)
    (hf : ∀ i : ℕ, i < 2 → ∀ j : ℕ, j < 2 → (b * ((j : ℤ) - i) + e) % 2 = 0 → a i ≤ U j)
    (hg : ∀ i : ℕ, i < 2 → ∀ j : ℕ, j < 2 → (b * ((j : ℤ) - i) + e - c) % 2 = 0 →
      exp (-t) * a i ≤ U j) :
    sqrt ((a 0 ^ 2 + a 1 ^ 2) / 2) * exp (-t ^ 2 / 8) ≤ (U 0 + U 1) / 2 := by
  obtain ⟨k, hk⟩ := hb
  obtain ⟨l, hl⟩ := hc
  by_cases he : e % 2 = 0
  · apply hp t (a 0) (a 1) (U 0) (U 1) ht (ha 0) (ha 1)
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
    apply hp t (a 0) (a 1) (U 1) (U 0) ht (ha 0) (ha 1)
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
    sqrt (volume m X) * (A * exp (-(m : ℝ) * t ^ 2 / 8)) ≤ avg m F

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
    simpa [volume, avg] using hF 0 (by simp)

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
    (hp : PairBound) (ht : 0 < t) (hb : Odd b) (ih : Estimate m t b) :
    Estimate (m + 1) t b := by
  intro e c hc A hA X hX F hF hm
  let C := A * exp (-(m : ℝ) * t ^ 2 / 8)
  let a := fun i => sqrt (volume m (branch m X i)) * C
  let U := fun j => avg m (fun y => F (2 * y + j))
  have hC : 0 ≤ C := mul_nonneg hA (exp_pos _).le
  have ha : ∀ i, 0 ≤ a i := fun i => mul_nonneg (sqrt_nonneg _) hC
  have aux : sqrt ((a 0 ^ 2 + a 1 ^ 2) / 2) * exp (-t ^ 2 / 8) ≤ (U 0 + U 1) / 2 := by
    apply match_pair hp ht hb (hc 0) e a U ha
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
  have hsq (i : ℕ) : a i ^ 2 = volume m (branch m X i) * C ^ 2 := by
    unfold a
    rw [mul_pow, sq_sqrt (by unfold volume; positivity)]
  have hs : (a 0 ^ 2 + a 1 ^ 2) / 2 = volume (m + 1) X * C ^ 2 := by
    rw [hsq, hsq, branch_vol hX]
    ring
  have hv : 0 ≤ volume (m + 1) X := by unfold volume; positivity
  rw [hs, sqrt_mul hv, sqrt_sq hC] at aux
  rw [avg_succ, show -((m + 1 : ℕ) : ℝ) * t ^ 2 / 8 =
    -(m : ℝ) * t ^ 2 / 8 + -t ^ 2 / 8 by push_cast; ring, exp_add]
  unfold C U at aux
  convert aux using 1
  ring

/-- Weighted binary estimate for the sequence of eighteen-coefficient blocks. -/
theorem lower (hpair : ∀ (t a b U V : ℝ), 0 < t → 0 ≤ a → 0 ≤ b → a ≤ U →
    Real.exp (-t) * b ≤ U → b ≤ V → Real.exp (-t) * a ≤ V →
    Real.sqrt ((a ^ 2 + b ^ 2) / 2) * Real.exp (-t ^ 2 / 8) ≤ (U + V) / 2) : Lower := by
  intro m X hX t ht F hF hm
  have hb : Odd ((3 : ℤ) ^ 20) := Odd.pow (by decide)
  have hc : ∀ i, Odd (coeff i) := fun i => Odd.pow (by decide)
  have h : ∀ l, Estimate l t ((3 : ℤ) ^ 20) := by
    intro l
    induction l with
    | zero => exact start_estimate _ _
    | succ m ih => exact split_estimate hpair ht hb ih
  have hh := h m 0 coeff hc 1 zero_le_one X hX F hF (by
    intro x hx y hy r hr w hw he
    rw [add_zero] at he
    rw [one_mul]
    exact hm x hx y hy r hr ⟨r, le_rfl, w, hw, he⟩)
  simpa only [one_mul, avg] using hh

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
    (hv : volume m (dest m X k) ≤ B * exp (g * k / 18)) :
    (∑ y ∈ range (2^m), if y ∈ dest m X k then exp (-t * k) else 0) / 2^m ≤
      B * exp ((g / 18 - t) * k) := by
  classical
  have hsub : dest m X k ⊆ range (2^m) := filter_subset _ _
  have hf : (range (2^m)).filter (fun y => y ∈ dest m X k) = dest m X k := by
    ext y
    rw [mem_filter]
    exact and_iff_right_of_imp (fun hy => hsub hy)
  rw [← sum_filter, hf, sum_const, nsmul_eq_mul]
  calc
    _ = volume m (dest m X k) * exp (-t * k) := by unfold volume; ring
    _ ≤ B * exp (g * k / 18) * exp (-t * k) :=
      mul_le_mul_of_nonneg_right hv (exp_pos _).le
    _ = _ := by rw [mul_assoc, ← Real.exp_add, show g * k / 18 + -t * k =
        (g / 18 - t) * k by ring]

/-- Start with the full terminal atom at m and add the discounted layers
in reverse order. The partial sum from k covers all hits of cost at least k. -/
theorem upper : Upper := by
  classical
  intro m X t g B ht hg hB hs hv
  let C := exp (45 * g / (18 * t))
  let W := fun k : ℕ => B * exp ((g / 18 - t) * k)
  let E := fun k y : ℕ => if y ∈ dest m X k then exp (-t * k) else 0
  have hc : 1 ≤ C := Real.one_le_exp_iff.2 (by positivity)
  have hr : (1 - exp (-t)) + exp (g / 18 - t) * C ≤ C := by
    dsimp [C]
    rw [show 45 * g / (18 * t) = 45 * (g / 18) / t by ring]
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
    · have hsuc : W (k + 1) = W k * exp (g / 18 - t) := by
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

/-- The lift factors cost at most three thousandths after taking logs. -/
private theorem moment_log {d v a p q : ℝ}
    (hv : 999 / 1000 * exp (-d) ≤ v)
    (h : sqrt v * exp a ≤ 1001 / 1000 * exp (-d) * exp p * exp q) :
    d / 2 + a ≤ p + q + 3 / 1000 := by
  have low : -(2 / 1000 : ℝ) ≤ log (999 / 1000) := by
    refine le_trans ?_ (one_sub_inv_le_log_of_pos (by norm_num))
    norm_num
  have high : log (1001 / 1000) ≤ (1 / 1000 : ℝ) := by
    refine le_trans (log_le_sub_one_of_pos (by norm_num)) ?_
    norm_num
  have h' := (mul_le_mul_of_nonneg_right (sqrt_le_sqrt hv) (exp_pos a).le).trans h
  have hlog := log_le_log (by positivity) h'
  rw [log_mul (by positivity) (by positivity), log_sqrt (by positivity),
      log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity)] at hlog
  simp only [log_exp] at hlog
  linarith only [hlog, low, high]

/-- The factor for the truncated geometric series fits a uniform linear cost. -/
private theorem moment_tail {n : ℕ} (hn : Window n) {d g t : ℝ}
    (hd : 1 / 2 ≤ d) (hg : 0 ≤ g) (ht : 0 < t)
    (htn : t * sqrt n = 3 / 2 * sqrt d) :
    45 * g / (18 * t) ≤ (10 / 3) * 2 ^ 33 * g := by
  have hd' : 1 / 2 ≤ sqrt d := le_sqrt_of_sq_le (by linarith only [hd])
  have hn' : sqrt n ≤ (2 : ℝ) ^ 33 := by
    refine sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have h : (n : ℝ) ≤ 2 ^ 66 := by exact_mod_cast hn.2
    linarith only [h]
  have hmin : (3 / 4 : ℝ) ≤ 2 ^ 33 * t := by
    linarith only [htn, hd', mul_le_mul_of_nonneg_left hn' ht.le]
  apply (div_le_iff₀ (by positivity : 0 < 18 * t)).2
  linarith only [mul_le_mul_of_nonneg_right hmin hg]

/-- Compare the binary moment at the square-root slope, or pay the linear deficit. -/
theorem costBound (hl : Lower) (hu : Upper) : CostBound := by
  intro n hn X hX d g hd hg hv hy
  by_cases hs : (132 / 5) * sqrt d / sqrt n ≤ g
  · exact Or.inl hs
  right
  have hn0 : 0 < (n : ℝ) := by
    have h : 0 < n := lt_of_lt_of_le (by norm_num) hn.1
    exact_mod_cast h
  have hd0 : 0 < d := by linarith only [hd]
  let t : ℝ := 3 / 2 * sqrt d / sqrt n
  have ht : 0 < t := by unfold t; positivity
  have htn : t * sqrt n = 3 / 2 * sqrt d :=
    div_mul_cancel₀ _ (by positivity : sqrt n ≠ 0)
  have hsl : g ≤ 18 * t * (44 / 45) := by
    refine (le_of_not_ge hs).trans ?_
    unfold t
    exact le_of_eq (by ring)
  obtain ⟨F, hF, hhit, hupper⟩ := hu (bits n) X t g _ ht hg (by positivity) hsl hy
  have hlog := moment_log hv ((hl (bits n) X hX t ht F hF hhit).trans hupper)
  have hbits : 5 * (bits n : ℝ) ≤ 8 * (n : ℝ) := by
    have hb : 5 * bits n ≤ 8 * n := by
      have h := hn.1
      unfold bits width w
      omega
    exact_mod_cast hb
  have hsq : t ^ 2 * (n : ℝ) = 9 / 4 * d := by
    have he := congrArg (fun x : ℝ => x ^ 2) htn
    rw [mul_pow, mul_pow, sq_sqrt hn0.le, sq_sqrt hd0.le] at he
    linarith only [he]
  have hdecay : -(45 / 100 : ℝ) * d ≤ -(bits n : ℝ) * t ^ 2 / 8 := by
    linarith only [hsq, mul_le_mul_of_nonneg_right hbits (sq_nonneg t)]
  have htail := moment_tail hn hd hg ht htn
  have hbudget : 2 * (extra : ℝ) + 1 + (10 / 3) * 2 ^ 33 ≤ 44 / 1000 * 2 ^ 40 := by
    norm_num [extra]
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ 40)).2
  linarith only [hlog, hdecay, htail, hd, mul_le_mul_of_nonneg_right hbudget hg]

/-- Twenty-five groups already pay for a factor of a thousand.
Each further group can only improve the ratio. -/
private lemma many_periods {n : ℕ} (hn : Window n) :
    1000 * P n ≤ 2 ^ bits n := by
  have hn' := hn.1
  norm_num at hn'
  have hw : 25 ≤ w n := by unfold w; omega
  have he : n - 1 ≤ 151 * w n := by unfold w; omega
  have hb : bits n = 240 * w n := by unfold bits width; omega
  have hp : (3 : ℕ) ^ 151 ≤ 2 ^ 240 := by norm_num
  have h25 : 1000 * ((3 : ℕ) ^ 151) ^ 25 ≤ (2 ^ 240) ^ 25 := by norm_num
  calc
    1000 * P n ≤ 1000 * 3 ^ (151 * w n) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) he)
    _ = 1000 * (3 ^ 151) ^ w n := by rw [pow_mul]
    _ ≤ (2 ^ 240) ^ w n := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hw
      rw [hk, pow_add, pow_add, ← mul_assoc]
      exact Nat.mul_le_mul h25 (Nat.pow_le_pow_left hp k)
    _ = 2 ^ bits n := by rw [hb, pow_mul]

/-- In one full period, multiplication by minus two preserves cardinalities. -/
private lemma one_period (n : ℕ) (A : Finset (ZMod (P n))) :
    ((range (P n)).filter fun x => pt n x ∈ A).card = A.card := by
  have h2 : IsUnit (2 : ZMod (P n)) := by
    have hc : Nat.Coprime 2 (P n) := by
      unfold P
      exact Nat.Coprime.pow_right _ (by norm_num)
    simpa using (ZMod.isUnit_iff_coprime 2 (P n)).2 hc
  have hb := IsUnit.isUnit_iff_mulLeft_bijective.mp h2.neg
  refine card_bij (fun x _ => pt n x) (fun x hx => (mem_filter.mp hx).2) ?_ ?_
  · intro x hx y hy hxy
    have hc : (x : ZMod (P n)) = (y : ZMod (P n)) := hb.1 hxy
    have hv := congrArg ZMod.val hc
    rwa [ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp hx).1),
      ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp hy).1)] at hv
  · intro z hz
    obtain ⟨v, hv⟩ := hb.2 z
    have hpt : pt n v.val = z := by
      unfold pt
      rw [ZMod.natCast_zmod_val]
      exact hv
    exact ⟨v.val, mem_filter.mpr ⟨mem_range.mpr v.val_lt, hpt.symm ▸ hz⟩, hpt⟩

private lemma whole_periods (n : ℕ) (A : Finset (ZMod (P n))) (k : ℕ) :
    ((range (k * P n)).filter fun x => pt n x ∈ A).card = k * A.card := by
  have h := one_period n A
  rw [card_filter] at h ⊢
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, sum_range_add, ih, Nat.succ_mul]
    refine congrArg (k * A.card + ·) ?_
    let f : ZMod (P n) → ℕ := fun u => if u ∈ A then 1 else 0
    calc
      ∑ i ∈ range (P n), f (pt n (k * P n + i)) =
          ∑ i ∈ range (P n), f (pt n i) := by
        refine sum_congr rfl fun i _ => congrArg f ?_
        simp only [pt, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add]
      _ = A.card := h

/-- Bracket the binary interval by the adjacent whole numbers of periods. -/
private lemma lift_count (n : ℕ) (A : Finset (ZMod (P n))) (D : ℕ)
    (hD : 1000 * P n ≤ D) :
    let c := ((range D).filter fun x => pt n x ∈ A).card
    999 * A.card * D ≤ c * (1000 * P n) ∧
      c * (1000 * P n) ≤ 1001 * A.card * D := by
  intro c
  let k := D / P n
  have hk : k * P n ≤ D := Nat.div_mul_le_self _ _
  have hs : D ≤ (k + 1) * P n := by
    have hm := Nat.mod_lt D (NeZero.pos (P n))
    have he : k * P n + D % P n = D := Nat.div_add_mod' _ _
    rw [Nat.add_mul, one_mul]
    omega
  have hlow : k * A.card ≤ c := by
    rw [← whole_periods n A k]
    exact card_le_card (filter_subset_filter _ (range_mono hk))
  have hhigh : c ≤ (k + 1) * A.card := by
    rw [← whole_periods n A (k + 1)]
    exact card_le_card (filter_subset_filter _ (range_mono hs))
  have hl : 999 * D ≤ 1000 * (k * P n) := by
    rw [Nat.add_mul, one_mul] at hs
    omega
  have hu : 1000 * ((k + 1) * P n) ≤ 1001 * D := by
    rw [Nat.add_mul, one_mul]
    omega
  constructor
  · calc
      999 * A.card * D = 999 * D * A.card := by ring
      _ ≤ 1000 * (k * P n) * A.card := Nat.mul_le_mul_right _ hl
      _ = k * A.card * (1000 * P n) := by ring
      _ ≤ c * (1000 * P n) := Nat.mul_le_mul_right _ hlow
  · calc
      c * (1000 * P n) ≤ (k + 1) * A.card * (1000 * P n) := Nat.mul_le_mul_right _ hhigh
      _ = 1000 * ((k + 1) * P n) * A.card := by ring
      _ ≤ 1001 * D * A.card := Nat.mul_le_mul_right _ hu
      _ = 1001 * A.card * D := by ring

theorem liftBounds : LiftBounds := by
  intro n hn A
  obtain ⟨hl, hu⟩ := lift_count n A (2 ^ bits n) (many_periods hn)
  have hp : (0 : ℝ) < P n := by unfold P; positivity
  unfold volume lifts
  constructor
  · rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast hl
  · rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast hu

private theorem translate_aux {n r : ℕ} {A S : Finset (ZMod (P n))}
    (hr : ∃ b : ZMod (P n), ∀ x y : ℕ,
      x < 2^bits n → y < 2^bits n → Hit (bits n) r x y →
        pt n y - pt n x + b ∈ S) :
    ∃ B : Finset (ZMod (P n)), B.card = (A + S).card ∧
      dest (bits n) (lifts n A) r ⊆ lifts n B := by
  classical
  obtain ⟨b,hb⟩ := hr
  refine ⟨(A + S) + {-b}, card_add_singleton _ _, ?_⟩
  intro y hy
  rw [dest, mem_filter, mem_range] at hy
  obtain ⟨ylt,x,hx,hit⟩ := hy
  rw [lifts, mem_filter, mem_range] at hx ⊢
  refine ⟨ylt, ?_⟩
  have he := hb x y hx.1 ylt hit
  have hs := Finset.add_mem_add (Finset.add_mem_add hx.2 he) (mem_singleton_self (-b))
  rw [← add_assoc, add_sub_cancel, add_neg_cancel_right] at hs
  exact hs

/-- Comparing volumes before and after lifting a minimizing set to binary words. -/
theorem growth_of_min (hl : LiftBounds) (hcost : CostBound)
    {n : ℕ} (hn : Window n) {T X : Finset (ZMod (P n))}
    (hr : Realizes n T) (hx : X.Nonempty) (hd : 1 / 2 ≤ loss n X.card)
    (hh : ∀ k : ℕ, ((X + k • T).card : ℝ) ≤ ((X + T).card / (X.card : ℝ)) ^ k * X.card) :
    let g := log ((X + T).card / (X.card : ℝ))
    (132 / 5) * sqrt (loss n X.card) / sqrt n ≤ g ∨ loss n X.card / 2^40 ≤ g := by
  let g := log ((X + T).card / (X.card : ℝ))
  have hpc : (0:ℝ) < P n := by unfold P; positivity
  have hxc : (0:ℝ) < X.card := by exact_mod_cast hx.card_pos
  have hr1 : 1 ≤ (X+T).card / (X.card : ℝ) := by
    apply (one_le_div hxc).2
    exact_mod_cast (card_le_card_add_right hr.1 : X.card ≤ (X + T).card)
  have hg : 0 ≤ g := log_nonneg hr1
  have hexp : exp (-(loss n X.card)) = X.card / (P n : ℝ) := by
    rw [loss, exp_neg, exp_log (by positivity), inv_div]
  apply hcost n hn (lifts n X) (filter_subset _ _) (loss n X.card) g hd hg
  · rw [hexp]
    exact (hl n hn X).1
  intro r hrt
  obtain ⟨B,hb,hB⟩ := translate_aux (A := X) (S := pay r • T) (hr.2 r hrt)
  have hvol : volume (bits n) (dest (bits n) (lifts n X) r) ≤ volume (bits n) (lifts n B) :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card hB)) (by positivity)
  have hpay : (pay r : ℝ) ≤ 2 * (extra : ℝ) + 1 + (r : ℝ) / 18 := by
    have he : pay r * 18 ≤ (2 * extra + 1) * 18 + r := by
      unfold pay numRows; omega
    have he' : (pay r : ℝ) * 18 ≤ (2 * (extra : ℝ) + 1) * 18 + r := by exact_mod_cast he
    linarith only [he']
  have hcard : (B.card : ℝ) ≤ exp (g * (2 * (extra : ℝ) + 1) + g * (r:ℝ) / 18) * X.card := by
    rw [hb]
    refine (hh (pay r)).trans (mul_le_mul_of_nonneg_right ?_ hxc.le)
    rw [← exp_log (lt_of_lt_of_le zero_lt_one hr1), ← exp_nat_mul, Real.exp_le_exp]
    change (pay r : ℝ) * g ≤ _
    linarith only [mul_le_mul_of_nonneg_left hpay hg]
  apply hvol.trans
  apply (hl n hn B).2.trans
  rw [hexp]
  calc
    _ ≤ 1001 / 1000 * (exp (g * (2 * (extra : ℝ) + 1) + g * (r:ℝ) / 18) * X.card / P n) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hcard hpc.le) (by norm_num)
    _ = _ := by rw [exp_add]; ring

private theorem phi_drop {n : ℕ} (hn : Window n) {x y : ℝ} (hy : 1 / 2 ≤ y)
    (h : (132 / 5) * sqrt x / sqrt n ≤ x - y ∨ x / 2 ^ 40 ≤ x - y) :
    phi y + (66 / 5) / sqrt n ≤ phi x := by
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by have := hn.1; omega)
  have hy0 : 0 < y := by linarith only [hy]
  have hyx : y ≤ x := by
    rcases h with h | h
    · exact sub_nonneg.mp (le_trans (by positivity) h)
    · linarith only [hy, h]
  have hx0 := hy0.trans_le hyx
  have hn' := Real.sqrt_pos_of_pos hn0
  have hs := Real.sqrt_le_sqrt hyx
  have hl := Real.log_le_log hy0 hyx
  unfold phi
  rcases h with h | h
  · have hs' : (66 / 5) / sqrt n ≤ sqrt x - sqrt y := by
      apply le_of_mul_le_mul_left _ (show 0 < 2 * sqrt x by positivity)
      rw [← mul_div_assoc]
      nlinarith only [h, sq_nonneg (sqrt x - sqrt y), Real.sq_sqrt hx0.le,
        Real.sq_sqrt hy0.le,
        show 2 * sqrt x * (66 / 5) / sqrt n = (132 / 5) * sqrt x / sqrt n by ring]
    linarith only [hs', hl]
  · have hlog : (1 : ℝ) / 2^40 ≤ log x - log y := by
      have hh := Real.one_sub_inv_le_log_of_pos (div_pos hx0 hy0)
      rw [inv_div, log_div hx0.ne' hy0.ne'] at hh
      apply le_trans _ hh
      have hb : y / x ≤ 1 - 1 / 2^40 :=
        (div_le_iff₀ hx0).mpr (by linarith only [h])
      linarith only [hb]
    have hsN : (2:ℝ)^24 * (66 / 5) ≤ sqrt n := by
      rw [Real.le_sqrt (by norm_num) hn0.le]
      have hb : (2:ℝ)^57 ≤ (n:ℝ) := by exact_mod_cast hn.1
      exact le_trans (by norm_num) hb
    have hinc : (66 / 5) / sqrt n ≤ (2:ℝ)^16 * (1 / 2^40) :=
      (div_le_iff₀ hn').mpr (by linarith only [hsN])
    linarith only [hs, hlog, hinc]

private theorem growth_loss {n : ℕ} {T A : Finset (ZMod (P n))}
    (hT : T.Nonempty) (hA : A.Nonempty) :
    loss n A.card - loss n (A + T).card =
      log ((A + T).card / (A.card : ℝ)) := by
  have hp : (0:ℝ) < P n := by unfold P; positivity
  have ha : (0:ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hb : (0:ℝ) < (A+T).card := by exact_mod_cast (hA.add hT).card_pos
  unfold loss
  rw [log_div hp.ne' ha.ne', log_div hp.ne' hb.ne', log_div hb.ne' ha.ne']
  ring

theorem grows {n : ℕ} (hn : Window n) {T : Finset (ZMod (P n))}
    (hr : Realizes n T) (hl : LiftBounds) (hc : CostBound) : Grows n T := by
  refine ⟨hr.1, ?_⟩
  intro A ha hd
  obtain ⟨X,hxa,hx,hmin,hpow⟩ := Route.Moment.minimize (T := T) ha
  have hp : (0:ℝ) < P n := by unfold P; positivity
  have hx0 : (0:ℝ) < X.card := by exact_mod_cast hx.card_pos
  have ha0 : (0:ℝ) < A.card := by exact_mod_cast ha.card_pos
  have hxt : (0:ℝ) < (X+T).card := by exact_mod_cast (hx.add hr.1).card_pos
  have hat : (0:ℝ) < (A+T).card := by exact_mod_cast (ha.add hr.1).card_pos
  have ha' : loss n (A+T).card ≤ loss n A.card := by
    exact log_le_log (div_pos hp hat)
      (div_le_div_of_nonneg_left hp.le ha0 (by exact_mod_cast
        (card_le_card_add_right hr.1 : A.card ≤ (A+T).card)))
  have hx' : loss n A.card ≤ loss n X.card :=
    log_le_log (div_pos hp ha0)
      (div_le_div_of_nonneg_left hp.le hx0 (Nat.cast_le.mpr (card_le_card hxa)))
  have hh := growth_of_min hl hc hn hr hx (hd.trans (ha'.trans hx')) hpow
  apply phi_drop hn hd
  rw [growth_loss hr.1 ha]
  have hlog := log_le_log (div_pos hxt hx0) hmin
  rcases hh with h | h
  · left
    apply le_trans _ (h.trans hlog)
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hx') (by norm_num)) (by positivity)
  · right
    exact le_trans (div_le_div_of_nonneg_right hx' (by positivity)) (h.trans hlog)

theorem grows_neg {n : ℕ} {T : Finset (ZMod (P n))} (h : Grows n T) : Grows n (-T) := by
  refine ⟨h.1.neg, ?_⟩
  intro A ha hd
  have hc : (-A + T).card = (A + -T).card := by
    rw [← Finset.card_neg (A + -T), neg_add, neg_neg]
  have hm := h.2 (-A) ha.neg
  rw [hc, Finset.card_neg] at hm
  exact hm hd

end ShortRoute
