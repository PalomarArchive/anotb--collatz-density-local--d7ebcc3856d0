module

public import Level.Route.Transfer
public import Level.Route.Threshold

/-! # Growing the preimage of a point, then excluding its complement -/

@[expose] public section
namespace Route

open Finset

private theorem scale_pos {n : ℕ} (hn : 0 < n) : 0 < scale n := by
  unfold scale
  positivity

private theorem singleton_loss {n : ℕ} {p : ℤ → Prop} {y : ℤ}
    (h : (fiber n p y).Nonempty) : loss n (fiber n p y).card ≤ Real.log (P n : ℝ) := by
  have hc : (1 : ℝ) ≤ (fiber n p y).card := by
    exact_mod_cast (show 1 ≤ (fiber n p y).card from h.card_pos)
  have hp : 0 < (P n : ℝ) := by unfold P; positivity
  exact Real.log_le_log (by positivity) (div_le_self hp.le hc)

private theorem majority {n k : ℕ} (hk : 0 < k) (h : loss n k < Real.log 2) : P n < 2 * k := by
  have hp : 0 < (P n : ℝ) := by unfold P; positivity
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  have hlt : (P n : ℝ) / k < 2 := lt_of_not_ge fun he =>
    h.not_ge (Real.log_le_log (by norm_num) he)
  exact_mod_cast (div_lt_iff₀ hkr).mp hlt

private theorem forward {q m : ℕ} {a : ℤ} (ha : ¬ (3 : ℤ) ∣ a)
    (hsize : ∀ i, i ≤ m → Size (q + 62 * i))
    (hc : ∀ n, Size n → Covers n)
    (hl : ∀ i, Link (q + 62 * i) (Routes q a i) (Routes q a (i + 1))) :
    ∀ i, i ≤ m →
    (fiber (q + 62 * i) (Routes q a i) a).Nonempty ∧
      loss (q + 62 * i) (fiber (q + 62 * i) (Routes q a i) a).card * scale (q + 62 * i) ≤
        Real.log (P q : ℝ) * scale q := by
  intro i
  induction i with
  | zero =>
    intro _
    rw [Nat.mul_zero, Nat.add_zero]
    have h : (fiber q (Routes q a 0) a).Nonempty := by
      classical
      refine ⟨0, ?_⟩
      simp only [fiber, mem_filter, mem_univ, ZMod.val_zero, Int.natCast_zero,
        mul_zero, add_zero, true_and]
      intro v ho hv
      refine ⟨v, ho, ?_, ?_, ?_, ?_⟩
      · simp
      · simpa using hv
      · simp
      · simp
    exact ⟨h, mul_le_mul_of_nonneg_right (singleton_loss h) (by unfold scale; positivity)⟩
  | succ i ih =>
    intro hi
    have hsi := hsize i (Nat.le_of_succ_le hi)
    obtain ⟨h0,h1⟩ := ih (Nat.le_of_succ_le hi)
    have f := fwd hsi (hc _ hsi) (hl i) ha ha h0
    rw [show q + 62 * (i + 1) = q + 62 * i + 62 by ring]
    exact ⟨f.1, f.2.trans h1⟩

private theorem back {q m : ℕ} {a : ℤ} (ha : ¬ (3 : ℤ) ∣ a)
    (hsize : ∀ i, i ≤ m → Size (q + 62 * i))
    (hc : ∀ n, Size n → Covers n)
    (hl : ∀ i, Link (q + 62 * i) (Routes q a i) (Routes q a (i + 1)))
    (j : ℕ) :
    ∀ i, j < i → i ≤ m → ∀ z : ℤ, ¬ (3 : ℤ) ∣ z →
    (fiber (q + 62 * i) (fun x => ¬ Routes q a i x) z).Nonempty →
    (fiber (q + 62 * j) (fun x => ¬ Routes q a j x) a).Nonempty ∧
      loss (q + 62 * j) (fiber (q + 62 * j) (fun x => ¬ Routes q a j x) a).card *
        scale (q + 62 * i) ≤
      loss (q + 62 * i) (fiber (q + 62 * i) (fun x => ¬ Routes q a i x) z).card *
        scale (q + 62 * j) := by
  intro i
  induction i with
  | zero => intro hi; exact (Nat.not_lt_zero _ hi).elim
  | succ i ih =>
    intro hji hi z hz h0
    have hsi := hsize i (Nat.le_of_succ_le hi)
    rw [show q + 62 * (i + 1) = q + 62 * i + 62 by ring] at h0 ⊢
    obtain ⟨h1,h2⟩ := bwd hsi (hc _ hsi) (hl i) ha hz h0
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hji) with h | h
    · subst j
      exact ⟨h1,h2⟩
    obtain ⟨h3,h4⟩ := ih h (Nat.le_of_succ_le hi) a ha h1
    refine ⟨h3, ?_⟩
    have hp := scale_pos (lt_of_lt_of_le (by positivity) hsi.1)
    apply le_of_mul_le_mul_right _ hp
    have hu := mul_le_mul_of_nonneg_right h4
      (show 0 ≤ scale (q + 62 * i + 62) by unfold scale; positivity)
    have hv := mul_le_mul_of_nonneg_right h2
      (show 0 ≤ scale (q + 62 * j) by unfold scale; positivity)
    linear_combination hu + hv

private theorem all_at_aux {q i j : ℕ} (hj : j < i)
    (hr : 2 ^ 224 ≤ q + 62 * j) (hr' : q + 62 * j ≤ 2 ^ 225)
    (hn : 2 ^ 1273 ≤ q + 62 * i) (hsize : ∀ k, k ≤ i → Size (q + 62 * k))
    (hq : 2 ^ 120 ≤ q) (hq' : q ≤ 2 ^ 122)
    (hc : ∀ n, Size n → Covers n)
    (hl : ∀ (a : ℤ) (i : ℕ), Link (q + 62 * i) (Routes q a i) (Routes q a (i + 1))) :
    AllRoutes q i := by
  intro a ha
  obtain ⟨hpos,hle⟩ := forward ha hsize hc (hl a) j hj.le
  have hgood := majority hpos.card_pos
    (lt_of_mul_lt_mul_right (hle.trans_lt (good_threshold hq hq' hr))
      (show 0 ≤ scale (q + 62 * j) by unfold scale; positivity))
  by_contra hbad
  have hf : (fiber (q + 62 * i) (fun x => ¬ Routes q a i x) 1).Nonempty := by
    classical
    refine ⟨0, ?_⟩
    simpa [fiber] using hbad
  obtain ⟨hbp,hbl⟩ := back ha hsize hc (hl a) j i hj le_rfl 1 (by norm_num) hf
  have hbound := hbl.trans (mul_le_mul_of_nonneg_right (singleton_loss hf)
    (show 0 ≤ scale (q + 62 * j) by unfold scale; positivity))
  have hbad' := majority hbp.card_pos
    (lt_of_mul_lt_mul_right (hbound.trans_lt (bad_threshold hr hr' hn))
      (show 0 ≤ scale (q + 62 * i) by unfold scale; positivity))
  have ht := fiber_compl (q + 62 * j) (Routes q a j) a
  omega

theorem all_at {q : ℕ} (hq : 2 ^ 120 ≤ q) (hq' : q ≤ 2 ^ 122)
    (hc : ∀ n, Size n → Covers n)
    (hl : ∀ (a : ℤ) (i : ℕ), Link (q + 62 * i) (Routes q a i) (Routes q a (i + 1))) :
    AllRoutes q (2 ^ 1268) := by
  let j : ℕ := 2 ^ 219
  let i : ℕ := 2 ^ 1268
  have hj : j < i := Nat.pow_lt_pow_right (by decide) (by decide)
  have hr : 2 ^ 224 ≤ q + 62 * j := by unfold j; omega
  have hr' : q + 62 * j ≤ 2 ^ 225 := by unfold j; omega
  have hn : 2 ^ 1273 ≤ q + 62 * i := by
    rw [show 1273 = 5 + 1268 by decide, pow_add]
    exact (Nat.mul_le_mul_right i (by decide : (2 : ℕ) ^ 5 ≤ 62)).trans (Nat.le_add_left _ _)
  have hsize : ∀ k, k ≤ i → Size (q + 62 * k) := by
    intro k hk
    refine ⟨hq.trans (Nat.le_add_right _ _), ?_⟩
    have ht : q ≤ i := hq'.trans (Nat.pow_le_pow_right (by decide) (by decide))
    calc q + 62 * k ≤ 2 ^ 6 * i := by omega
         _ = 2 ^ (6 + 1268) := (pow_add _ _ _).symm
         _ ≤ 2 ^ 70000 := Nat.pow_le_pow_right (by decide) (by decide)
  exact all_at_aux hj hr hr' hn hsize hq hq' hc hl

end Route
