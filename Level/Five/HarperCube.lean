module

public import Level.Five.HarperJoin

/-!
# Low-bit recursion for ordered marks

As in the weighted recursion in Level.Route.MLower, each input parity
has an unmarked branch and a marked branch. An odd multiplier and an
odd first coefficient place them in distinct output parities. The two
smaller cubes can then be joined using the binomial polygon.
-/

@[expose] public section
namespace FourRoute.Harper
open Finset
open Route.Moment (Marks)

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

private theorem binary_sum (k : ℕ) (F : ℕ → ℕ) :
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

private theorem branch_card {m : ℕ} {X : Finset ℕ} (hX : X ⊆ range (2 ^ (m + 1))) :
    X.card = (branch m X 0).card + (branch m X 1).card := by
  have h := binary_sum (2 ^ m) (fun i => if i ∈ X then 1 else (0 : ℕ))
  have hf : (range (2 ^ (m + 1))).filter (fun i => i ∈ X) = X := by
    ext i
    rw [mem_filter]
    exact ⟨And.right, fun hi => ⟨hX hi, hi⟩⟩
  rw [← pow_succ] at h
  simpa only [sum_boole, hf, Nat.cast_id, branch] using h

private theorem bit_lt {m y j : ℕ} (hy : y < 2 ^ m) (hj : j < 2) :
    2 * y + j < 2 ^ (m + 1) := by
  rw [pow_succ]
  omega

private theorem merge (m r a b u v : ℕ) (ha : a ≤ 2 ^ m) (hb : b ≤ 2 ^ m)
    (hu : curve m r a ≤ u) (hv : curve m r b ≤ v)
    (hu' : ∀ k, r = k + 1 → curve m k b ≤ u) (hv' : ∀ k, r = k + 1 → curve m k a ≤ v) :
    curve (m + 1) r ((a : ℝ) + b) ≤ (u : ℝ) + v := by
  cases r with
  | zero =>
    have h := curve_no_marks (show a + b ≤ 2 ^ (m + 1) by rw [pow_succ]; omega)
    rw [Nat.cast_add] at h
    rw [curve_no_marks ha] at hu
    rw [curve_no_marks hb] at hv
    rw [h]
    exact add_le_add hu hv
  | succ r =>
    rcases le_total b a with h | h
    · exact (curve_join m r a b h ha).trans (add_le_add hu (max_le hv (hv' r rfl)))
    · rw [add_comm (a : ℝ), add_comm (u : ℝ)]
      exact (curve_join m r b a h hb).trans (add_le_add hv (max_le hu (hu' r rfl)))

private theorem parity_pair (m r : ℕ) (a u : ℕ → ℕ) (ha : ∀ i, a i ≤ 2 ^ m)
    {b c : ℤ} (hb : Odd b) (hc : Odd c) (e : ℤ)
    (hf : ∀ i j : ℕ, j < 2 → (b * ((j : ℤ) - i) + e) % 2 = 0 → curve m r (a i) ≤ u j)
    (hg : ∀ i j : ℕ, j < 2 → (b * ((j : ℤ) - i) + e - c) % 2 = 0 →
      ∀ k, r = k + 1 → curve m k (a i) ≤ u j) :
    curve (m + 1) r ((a 0 : ℝ) + a 1) ≤ (u 0 : ℝ) + u 1 := by
  obtain ⟨l, hl⟩ := hb
  obtain ⟨q, hq⟩ := hc
  by_cases he : e % 2 = 0
  · refine merge m r _ _ _ _ (ha 0) (ha 1) (hf 0 0 (by decide) ?_) (hf 1 1 (by decide) ?_)
      (hg 1 0 (by decide) ?_) (hg 0 1 (by decide) ?_) <;> norm_num <;> omega
  · rw [add_comm (u 0 : ℝ)]
    refine merge m r _ _ _ _ (ha 0) (ha 1) (hf 0 1 (by decide) ?_) (hf 1 0 (by decide) ?_)
      (hg 1 1 (by decide) ?_) (hg 0 0 (by decide) ?_) <;> norm_num <;> omega

/-- A low-bit descent either keeps the ordered coefficients or consumes
their first one. -/
private theorem descend_free {m r : ℕ} {b e : ℤ} {c : ℕ → ℤ} {X Y : Finset ℕ}
    (h : Covers (m + 1) r b e c X Y) {i j : ℕ} (hj : j < 2) {d : ℤ}
    (hd : b * ((j : ℤ) - i) + e = 2 * d) :
    Covers m r b d c (branch m X i) (branch m Y j) := by
  intro x hx y hy k hk w hw he
  have hg := lift_move (r := 0) (hd.trans (zero_add _).symm) he
  rw [zero_add] at hg
  exact mem_filter.mpr ⟨mem_range.mpr hy,
    h _ (mem_filter.mp hx).2 _ (bit_lt hy hj) k hk _ (no_mark hw) hg⟩

private theorem descend_paid {m r : ℕ} {b e : ℤ} {c : ℕ → ℤ} {X Y : Finset ℕ}
    (h : Covers (m + 1) (r + 1) b e c X Y) {i j : ℕ} (hj : j < 2) {d : ℤ}
    (hd : b * ((j : ℤ) - i) + e = c 0 + 2 * d) :
    Covers m r b d (fun k => c (k + 1)) (branch m X i) (branch m Y j) := by
  intro x hx y hy k hk w hw he
  exact mem_filter.mpr ⟨mem_range.mpr hy,
    h _ (mem_filter.mp hx).2 _ (bit_lt hy hj) (k + 1) (Nat.succ_le_succ hk) _
      (first_mark hw) (lift_move hd he)⟩

/-- Discrete Harper bound for any odd multiplier, integral offset and
ordered sequence of odd coefficients. -/
theorem covers_curve {m r : ℕ} {b e : ℤ} {c : ℕ → ℤ} (hb : Odd b) (hc : ∀ i, Odd (c i))
    {X Y : Finset ℕ} (hX : X ⊆ range (2 ^ m)) (hY : Y ⊆ range (2 ^ m))
    (h : Covers m r b e c X Y) : curve m r X.card ≤ Y.card := by
  induction m generalizing r e c X Y with
  | zero =>
    rcases X.eq_empty_or_nonempty with h0 | ⟨x, hx⟩
    · simp [h0]
    have h1 : X.card = 1 := by
      have hle := card_le_card hX
      rw [card_range, pow_zero] at hle
      exact le_antisymm hle (card_pos.mpr ⟨x, hx⟩)
    have hw : Marks c 0 0 0 := ⟨fun _ => 0, by simp⟩
    have hy := h x hx 0 (by simp) 0 (Nat.zero_le r) 0 hw (by simp [Int.ModEq])
    have hb0 : ball 0 (r + 1) = 1 := by
      rw [ball, sum_range_succ']
      simp
    rw [h1, Nat.cast_one, curve_one, hb0]
    exact Nat.cast_le.mpr (card_pos.mpr ⟨0, hy⟩)
  | succ m ih =>
    rw [branch_card hX, branch_card hY, Nat.cast_add, Nat.cast_add]
    refine parity_pair m r (fun i => (branch m X i).card) (fun i => (branch m Y i).card)
      (fun i => (card_le_card (filter_subset _ _)).trans_eq (card_range _)) hb (hc 0) e ?_ ?_
    · intro i j hj he
      let d := (b * ((j : ℤ) - i) + e) / 2
      have hd : b * ((j : ℤ) - i) + e = 2 * d := by unfold d; omega
      exact ih hc (filter_subset _ _) (filter_subset _ _) (descend_free h hj hd)
    · intro i j hj he k hk
      subst r
      let d := (b * ((j : ℤ) - i) + e - c 0) / 2
      have hd : b * ((j : ℤ) - i) + e = c 0 + 2 * d := by unfold d; omega
      exact ih (fun n => hc (n + 1)) (filter_subset _ _) (filter_subset _ _)
        (descend_paid h hj hd)

end FourRoute.Harper
end
