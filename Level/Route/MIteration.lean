module

public import Level.Route.MDefs

/-!
# Two majorities from conditional moment bounds

The loss can fall below one half before the final block. We only
telescope the potential when the loss at the destination is still
at least one half, so that each preceding step is in its domain.
-/

@[expose] public section

namespace Route.Moment

open Finset Real

private noncomputable def climb (n : ℕ) : ℝ := (44 / 31) * sqrt n

private theorem climb_step {n : ℕ} (hn : Window n) :
    climb (n + 62) - climb n ≤ 44 / sqrt n := by
  have hn' : 0 < n := lt_of_lt_of_le (by positivity) hn.1
  apply (le_div_iff₀ (by positivity : 0 < sqrt (n : ℝ))).2
  unfold climb
  push_cast
  have h₁ := sq_sqrt (show 0 ≤ (n : ℝ) by positivity)
  have h₂ := sq_sqrt (show 0 ≤ (n : ℝ) + 62 by positivity)
  nlinarith only [h₁, h₂, sq_nonneg (sqrt ((n : ℝ) + 62) - sqrt n)]

private theorem singleton_loss {n : ℕ} {p : ℤ → Prop} {y : ℤ}
    (h : (fiber n p y).Nonempty) : loss n (fiber n p y).card ≤ log (P n : ℝ) := by
  have hc : (1 : ℝ) ≤ (fiber n p y).card := by
    exact_mod_cast (show 1 ≤ (fiber n p y).card from h.card_pos)
  have hp : 0 < (P n : ℝ) := by unfold P; positivity
  exact log_le_log (by positivity) (div_le_self hp.le hc)

private theorem majority {n k : ℕ} (hk : 0 < k) (h : loss n k < 1 / 2) :
    P n < 2 * k := by
  have hp : 0 < (P n : ℝ) := by unfold P; positivity
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  have hl : loss n k < log 2 := h.trans (by linarith only [log_two_gt_d9])
  have hlt : (P n : ℝ) / k < 2 := lt_of_not_ge fun he =>
    hl.not_ge (log_le_log (by norm_num) he)
  exact_mod_cast (div_lt_iff₀ hkr).mp hlt

private theorem forward {q : ℕ} {a : ℤ} (ha : ¬ (3 : ℤ) ∣ a)
    (hsize : ∀ i, i ≤ q → Window (q + 62 * i))
    (hstep : StepBounds) (hc : ∀ n, Window n → Each n)
    (hl : ∀ i, Link (q + 62 * i) (Routes q a i) (Routes q a (i + 1))) :
    ∀ i, i ≤ q →
    (fiber (q + 62 * i) (Routes q a i) a).Nonempty ∧
    (1 / 2 ≤ loss (q + 62 * i) (fiber (q + 62 * i) (Routes q a i) a).card →
      phi (loss (q + 62 * i) (fiber (q + 62 * i) (Routes q a i) a).card) +
        (climb (q + 62 * i) - climb q) ≤ phi (log (P q : ℝ))) := by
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
    refine ⟨h, fun he => ?_⟩
    rw [sub_self, add_zero]
    exact phi_mono (lt_of_lt_of_le (by norm_num) he) (singleton_loss h)
  | succ i ih =>
    intro hi
    have hs := hsize i (Nat.le_of_succ_le hi)
    obtain ⟨h0, h1⟩ := ih (Nat.le_of_succ_le hi)
    obtain ⟨h2, hd⟩ := (hstep hs (hc _ hs) (hl i) ha ha).1 h0
    rw [show q + 62 * (i + 1) = q + 62 * i + 62 by ring]
    refine ⟨h2, fun he => ?_⟩
    have hj := hd.2 he
    rw [min_eq_left (Nat.cast_le.mpr (Nat.le_add_right _ _))] at hj
    linarith only [climb_step hs, hj, h1 (he.trans hd.1)]

private theorem backward {q : ℕ} {a : ℤ} (ha : ¬ (3 : ℤ) ∣ a)
    (hsize : ∀ i, i ≤ q → Window (q + 62 * i))
    (hstep : StepBounds) (hc : ∀ n, Window n → Each n)
    (hl : ∀ i, Link (q + 62 * i) (Routes q a i) (Routes q a (i + 1)))
    (j : ℕ) :
    ∀ i, j < i → i ≤ q → ∀ z : ℤ, ¬ (3 : ℤ) ∣ z →
    (fiber (q + 62 * i) (fun x => ¬ Routes q a i x) z).Nonempty →
    (fiber (q + 62 * j) (fun x => ¬ Routes q a j x) a).Nonempty ∧
    (1 / 2 ≤ loss (q + 62 * j) (fiber (q + 62 * j) (fun x => ¬ Routes q a j x) a).card →
      1 / 2 ≤ loss (q + 62 * i) (fiber (q + 62 * i) (fun x => ¬ Routes q a i x) z).card ∧
      phi (loss (q + 62 * j) (fiber (q + 62 * j) (fun x => ¬ Routes q a j x) a).card) +
        (climb (q + 62 * i) - climb (q + 62 * j)) ≤
      phi (loss (q + 62 * i) (fiber (q + 62 * i) (fun x => ¬ Routes q a i x) z).card)) := by
  intro i
  induction i with
  | zero => intro hi; exact (Nat.not_lt_zero _ hi).elim
  | succ i ih =>
    intro hji hi z hz h0
    have hs := hsize i (Nat.le_of_succ_le hi)
    rw [show q + 62 * (i + 1) = q + 62 * i + 62 by ring] at h0 ⊢
    obtain ⟨h1, hd⟩ := (hstep hs (hc _ hs) (hl i) ha hz).2 h0
    have hj := hd.2
    rw [min_eq_right (Nat.cast_le.mpr (Nat.le_add_right _ _))] at hj
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hji) with h | h
    · subst j
      refine ⟨h1, fun he => ⟨he.trans hd.1, ?_⟩⟩
      linarith only [climb_step hs, hj he]
    obtain ⟨h2, h3⟩ := ih h (Nat.le_of_succ_le hi) a ha h1
    refine ⟨h2, fun he => ?_⟩
    obtain ⟨hlow, h4⟩ := h3 he
    refine ⟨hlow.trans hd.1, ?_⟩
    linarith only [climb_step hs, hj hlow, h4]

/-- At the intermediate precision both the routes and their complement
would occupy more than half of the same fiber if a destination were missing. -/
theorem all_at {q : ℕ} (hq : 2 ^ 121 ≤ q) (hq' : q ≤ 2 ^ 122) (hep : Endpoint q)
    (hstep : StepBounds) (hc : ∀ n, Window n → Each n)
    (hl : ∀ (a : ℤ) (i : ℕ), Link (q + 62 * i) (Routes q a i) (Routes q a (i + 1))) :
    AllRoutes q q := by
  intro a ha
  let j := q / 24
  have hj : j < q := by unfold j; omega
  have hsize : ∀ i, i ≤ q → Window (q + 62 * i) := by
    intro i hi
    exact ⟨hq.trans (Nat.le_add_right _ _), by omega⟩
  obtain ⟨hsmall, hlarge⟩ := hep
  obtain ⟨hpos, hle⟩ := forward ha hsize hstep hc (hl a) j hj.le
  have hgood := majority hpos.card_pos (n := q + 62 * j) (by
    apply lt_of_not_ge
    intro he
    have hphi := phi_mono (by norm_num) he
    have hf := hle he
    unfold climb at hf
    unfold j at hphi hf
    linarith only [hsmall, hphi, hf])
  by_contra hbad
  have hf : (fiber (q + 62 * q) (fun x => ¬ Routes q a q x) 1).Nonempty := by
    classical
    refine ⟨0, ?_⟩
    simpa [fiber] using hbad
  obtain ⟨hbp, hbl⟩ := backward ha hsize hstep hc (hl a) j q hj le_rfl 1 (by norm_num) hf
  have hbad' := majority hbp.card_pos (n := q + 62 * j) (by
    apply lt_of_not_ge
    intro he
    obtain ⟨h0, h1⟩ := hbl he
    have h2 := phi_mono (lt_of_lt_of_le (by norm_num) h0) (singleton_loss hf)
    have hphi := phi_mono (by norm_num) he
    unfold climb at h1
    unfold j at hphi h1
    linarith only [hlarge, hphi, h1, h2])
  have ht := fiber_compl (q + 62 * j) (Routes q a j) a
  omega

end Route.Moment
