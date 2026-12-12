module

public import Level.ShortRoute.Defs

/-! # Potential drop, endpoint comparisons, and two opposed majorities -/

@[expose] public section
namespace ShortRoute

open Finset
open scoped Pointwise
open Route (P w width bits fiber fiber_compl loss)
open Route.Moment (Marks pt lifts volume)
open Real

private lemma loss_card (n : ℕ) {k l : ℕ} (hk : 0 < k) (h : k ≤ l) :
    loss n l ≤ loss n k := by
  have hp : 0 < (P n : ℝ) := by unfold P; positivity
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have h' : (k : ℝ) ≤ l := by exact_mod_cast h
  exact log_le_log (div_pos hp (hk'.trans_le h'))
    (div_le_div_of_nonneg_left hp.le hk' h')

private lemma loss_lift {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    loss (n + 20) (k * 3 ^ 20) = loss n k := by
  unfold loss
  rw [P_next hn, Nat.mul_comm k, Nat.cast_mul, Nat.cast_mul,
    mul_div_mul_left _ _ (by positivity)]

/-- Compare both endpoints with the loss before and after adding the shifts. -/
private lemma drop_between {n i k j l : ℕ} {A T : Finset (ZMod (P n))}
    (hmin : min i j = n) (ha : A.Nonempty) (hg : Grows n T)
    (hin : loss n A.card ≤ loss i k) (hout : loss j l ≤ loss n (A + T).card) :
    Drops i k j l := by
  have hmid := loss_card n ha.card_pos (card_le_card_add_right hg.1)
  refine ⟨hout.trans (hmid.trans hin), ?_⟩
  intro h
  have hp : 0 < loss j l := lt_of_lt_of_le (by norm_num) h
  rw [← Nat.cast_min, hmin]
  calc
    phi (loss j l) + (66 / 5) / sqrt n
        ≤ phi (loss n (A + T).card) + (66 / 5) / sqrt n :=
          add_le_add (phi_mono hp hout) le_rfl
    _ ≤ phi (loss n A.card) := hg.2 A ha (h.trans hout)
    _ ≤ phi (loss i k) := phi_mono ((hp.trans_le hout).trans_le hmid) hin

/-- A small target slice gives the forward estimate. A large slice of
missing targets gives the estimate in the opposite direction. -/
theorem stepBounds : StepBounds := by
  intro n p r hw he hl y z hy hz
  have hn : 1 ≤ n := le_trans (by norm_num) hw.1
  constructor
  · intro h
    obtain ⟨t, ht, hsmall⟩ := small_slice hn r hz
    have hg := (he t y ht).2
    have hcard := (Nat.mul_le_mul_right (3 ^ 20) (forward_sum hl ht hy)).trans hsmall
    have hpos := Nat.mul_pos (h.add hg.1).card_pos (show 0 < 3 ^ 20 by positivity)
    refine ⟨card_pos.mp (hpos.trans_le hcard), ?_⟩
    have hout := loss_card (n + 20) hpos hcard
    rw [loss_lift hn] at hout
    exact drop_between (min_eq_left (Nat.le_add_right n 20)) h hg le_rfl hout
  · intro h
    obtain ⟨t, ht, hlarge⟩ := large_slice hn (fun x => ¬ r x) hz
    obtain ⟨A, hcard, hback⟩ := back_sum hl ht hy
    rw [← hcard] at hlarge
    have ha : A.Nonempty := by
      apply card_pos.mp
      have hpos := h.card_pos.trans_le hlarge
      by_contra! he
      rw [Nat.eq_zero_of_le_zero he, zero_mul] at hpos
      exact (lt_irrefl _) hpos
    have hg := (he t y ht).1
    have hpos := (ha.add hg.1).card_pos
    refine ⟨card_pos.mp (hpos.trans_le hback), ?_⟩
    have hin := loss_card (n + 20) h.card_pos hlarge
    rw [loss_lift hn] at hin
    exact drop_between (min_eq_right (Nat.le_add_right n 20)) ha hg hin
      (loss_card n hpos hback)

/-- Bound the entire potential difference, including the negative log at 1/2. -/
private theorem period_difference {n : ℕ} (hn : 1 < n) (hn' : n ≤ 2 ^ 66) :
    phi (log (P n : ℝ)) - phi (1 / 2) ≤
      21 / 20 * sqrt n + 2 ^ 16 * 100 := by
  have hp : log (P n : ℝ) = ((n - 1 : ℕ) : ℝ) * log 3 := by
    unfold P
    rw [Nat.cast_pow, Nat.cast_ofNat, log_pow]
  have hpos : 0 < log (P n : ℝ) := by
    rw [hp]
    exact mul_pos (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hn)) (log_pos (by norm_num))
  have hsize : log (P n : ℝ) ≤ 11 / 10 * (n : ℝ) := by
    rw [hp, mul_comm (11 / 10 : ℝ)]
    exact mul_le_mul (Nat.cast_le.mpr (Nat.sub_le n 1))
      (by linarith only [log_three_lt_d9]) (log_nonneg (by norm_num)) (Nat.cast_nonneg n)
  have hs : sqrt (log (P n : ℝ)) ≤ 21 / 20 * sqrt n := by
    refine sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [mul_pow, sq_sqrt (Nat.cast_nonneg n)]
    linarith only [hsize, Nat.cast_nonneg (α := ℝ) n]
  have hl : log (log (P n : ℝ)) - log (1 / 2) ≤ 100 := by
    rw [← log_div hpos.ne' (by norm_num)]
    have hnR : (n : ℝ) ≤ 2 ^ 66 := by exact_mod_cast hn'
    calc
      _ ≤ log ((2 : ℝ) ^ 68) := log_le_log (by positivity) (by linarith only [hnR, hsize])
      _ ≤ 100 := by
        rw [log_pow]
        norm_num
        linarith only [log_two_lt_d9]
  unfold phi
  linarith only [hs, hl, sqrt_nonneg (1 / 2)]

/-- The logarithmic allowance is at most two hundredths of the initial square root. -/
private theorem log_allowance {q : ℕ} (hq : 2 ^ 57 ≤ q) :
    (2 : ℝ) ^ 16 * 100 ≤ 2 / 100 * sqrt q := by
  have hqR : (2 : ℝ) ^ 57 ≤ q := by exact_mod_cast hq
  have h : (2 : ℝ) ^ 16 * 100 * (100 / 2) ≤ sqrt q :=
    le_sqrt_of_sq_le (le_trans (by norm_num) hqR)
  linarith only [h]

/-- Potential distances to the threshold at the two ends of the block interval. -/
theorem endpoints {q : ℕ} (hq : 2 ^ 57 ≤ q) (hq' : q ≤ 2 ^ 58) : Endpoint q := by
  let r := q + 20 * (3 * q / 20)
  let u := q + 20 * (6 * q)
  have hlarge : 10000 ≤ q := le_trans (by norm_num) hq
  have hs : 0 < sqrt q := sqrt_pos.2 (Nat.cast_pos.mpr (by omega))
  have hrlo : 199 / 100 * sqrt q ≤ sqrt r := by
    have hn : 39601 * q ≤ 10000 * r := by unfold r; omega
    have hc : 39601 * (q : ℝ) ≤ 10000 * (r : ℝ) := by exact_mod_cast hn
    apply le_sqrt_of_sq_le
    rw [mul_pow, sq_sqrt (Nat.cast_nonneg q)]
    linarith only [hc]
  have hrhi : sqrt r ≤ 2 * sqrt q := by
    have hn : r ≤ 4 * q := by unfold r; omega
    have hc : (r : ℝ) ≤ 4 * (q : ℝ) := by exact_mod_cast hn
    refine sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [mul_pow, sq_sqrt (Nat.cast_nonneg q)]
    linarith only [hc]
  have hulo : 11 * sqrt q ≤ sqrt u := by
    have hn : 121 * q ≤ u := by unfold u; omega
    have hc : 121 * (q : ℝ) ≤ (u : ℝ) := by exact_mod_cast hn
    apply le_sqrt_of_sq_le
    rw [mul_pow, sq_sqrt (Nat.cast_nonneg q)]
    linarith only [hc]
  have hu : u ≤ 2 ^ 66 := by
    unfold u
    norm_num at hq' ⊢
    omega
  have hdq := period_difference (n := q) (by omega) (le_trans hq' (by norm_num))
  have hdu := period_difference (n := u) (by unfold u; omega) hu
  have ha := log_allowance hq
  change phi (log (P q : ℝ)) < phi (1/2) + 33/25 * (sqrt r - sqrt q) ∧
    phi (log (P u : ℝ)) < phi (1/2) + 33/25 * (sqrt u - sqrt r)
  constructor
  · linarith only [hs, ha, hdq, hrlo]
  · linarith only [hs, ha, hdu, hulo, hrhi]

private noncomputable def climb (n : ℕ) : ℝ := (33 / 25) * sqrt n

private theorem climb_step {n : ℕ} (hn : Window n) :
    climb (n + 20) - climb n ≤ (66 / 5) / sqrt n := by
  have hn' : 0 < n := lt_of_lt_of_le (by positivity) hn.1
  apply (le_div_iff₀ (by positivity : 0 < sqrt (n : ℝ))).2
  unfold climb
  push_cast
  have h₁ := sq_sqrt (show 0 ≤ (n : ℝ) by positivity)
  have h₂ := sq_sqrt (show 0 ≤ (n : ℝ) + 20 by positivity)
  nlinarith only [h₁, h₂, sq_nonneg (sqrt ((n : ℝ) + 20) - sqrt n)]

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
    (hsize : ∀ i, i ≤ 6 * q → Window (q + 20 * i))
    (hstep : StepBounds) (hc : ∀ n, Window n → Each n)
    (hl : ∀ i, Link (q + 20 * i) (Routes q a i) (Routes q a (i + 1))) :
    ∀ i, i ≤ 6 * q →
    (fiber (q + 20 * i) (Routes q a i) a).Nonempty ∧
    (1 / 2 ≤ loss (q + 20 * i) (fiber (q + 20 * i) (Routes q a i) a).card →
      phi (loss (q + 20 * i) (fiber (q + 20 * i) (Routes q a i) a).card) +
        (climb (q + 20 * i) - climb q) ≤ phi (log (P q : ℝ))) := by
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
    rw [show q + 20 * (i + 1) = q + 20 * i + 20 by ring]
    refine ⟨h2, fun he => ?_⟩
    have hj := hd.2 he
    rw [min_eq_left (Nat.cast_le.mpr (Nat.le_add_right _ _))] at hj
    linarith only [climb_step hs, hj, h1 (he.trans hd.1)]

private theorem backward {q : ℕ} {a : ℤ} (ha : ¬ (3 : ℤ) ∣ a)
    (hsize : ∀ i, i ≤ 6 * q → Window (q + 20 * i))
    (hstep : StepBounds) (hc : ∀ n, Window n → Each n)
    (hl : ∀ i, Link (q + 20 * i) (Routes q a i) (Routes q a (i + 1)))
    (j : ℕ) :
    ∀ i, j < i → i ≤ 6 * q → ∀ z : ℤ, ¬ (3 : ℤ) ∣ z →
    (fiber (q + 20 * i) (fun x => ¬ Routes q a i x) z).Nonempty →
    (fiber (q + 20 * j) (fun x => ¬ Routes q a j x) a).Nonempty ∧
    (1 / 2 ≤ loss (q + 20 * j) (fiber (q + 20 * j) (fun x => ¬ Routes q a j x) a).card →
      1 / 2 ≤ loss (q + 20 * i) (fiber (q + 20 * i) (fun x => ¬ Routes q a i x) z).card ∧
      phi (loss (q + 20 * j) (fiber (q + 20 * j) (fun x => ¬ Routes q a j x) a).card) +
        (climb (q + 20 * i) - climb (q + 20 * j)) ≤
      phi (loss (q + 20 * i) (fiber (q + 20 * i) (fun x => ¬ Routes q a i x) z).card)) := by
  intro i
  induction i with
  | zero => intro hi; exact (Nat.not_lt_zero _ hi).elim
  | succ i ih =>
    intro hji hi z hz h0
    have hs := hsize i (Nat.le_of_succ_le hi)
    rw [show q + 20 * (i + 1) = q + 20 * i + 20 by ring] at h0 ⊢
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
theorem all_at {q : ℕ} (hq : 2 ^ 57 ≤ q) (hq' : q ≤ 2 ^ 58) (hep : Endpoint q)
    (hstep : StepBounds) (hc : ∀ n, Window n → Each n)
    (hl : ∀ (a : ℤ) (i : ℕ), Link (q + 20 * i) (Routes q a i) (Routes q a (i + 1))) :
    AllRoutes q (6 * q) := by
  intro a ha
  let j := 3 * q / 20
  have hj : j < 6 * q := by unfold j; omega
  have hsize : ∀ i, i ≤ 6 * q → Window (q + 20 * i) := by
    intro i hi
    exact ⟨hq.trans (Nat.le_add_right _ _), by omega⟩
  obtain ⟨hsmall, hlarge⟩ := hep
  obtain ⟨hpos, hle⟩ := forward ha hsize hstep hc (hl a) j hj.le
  have hgood := majority hpos.card_pos (n := q + 20 * j) (by
    apply lt_of_not_ge
    intro he
    have hphi := phi_mono (by norm_num) he
    have hf := hle he
    unfold climb at hf
    unfold j at hphi hf
    linarith only [hsmall, hphi, hf])
  by_contra hbad
  have hf : (fiber (q + 20 * (6 * q)) (fun x => ¬ Routes q a (6 * q) x) 1).Nonempty := by
    classical
    refine ⟨0, ?_⟩
    simpa [fiber] using hbad
  obtain ⟨hbp, hbl⟩ := backward ha hsize hstep hc (hl a) j (6 * q) hj le_rfl 1 (by norm_num) hf
  have hbad' := majority hbp.card_pos (n := q + 20 * j) (by
    apply lt_of_not_ge
    intro he
    obtain ⟨h0, h1⟩ := hbl he
    have h2 := phi_mono (lt_of_lt_of_le (by norm_num) h0) (singleton_loss hf)
    have hphi := phi_mono (by norm_num) he
    unfold climb at h1
    unfold j at hphi h1
    linarith only [hlarge, hphi, h1, h2])
  have ht := fiber_compl (q + 20 * j) (Routes q a j) a
  omega

end ShortRoute
