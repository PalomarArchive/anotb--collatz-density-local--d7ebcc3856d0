module

public import Level.Six.Defs

/-! # Two opposed majorities for a dense target -/

@[expose] public section
namespace NineRoute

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
    loss (n + 9) (k * 3 ^ 9) = loss n k := by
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
  rw [← Nat.cast_min, hmin]
  calc
    phi (loss j l) + 7 / sqrt n
        ≤ phi (loss n (A + T).card) + 7 / sqrt n :=
          add_le_add (phi_mono h hout) le_rfl
    _ ≤ phi (loss n A.card) := hg.2 A ha (h.trans hout)
    _ ≤ phi (loss i k) := phi_mono ((h.trans hout).trans hmid) hin

/-- A small target slice gives the forward estimate. A large slice of
missing targets gives the estimate in the opposite direction. -/
theorem stepBounds : StepBounds := by
  intro n p r hw he hl y z hy hz
  have hn : 1 ≤ n := le_trans (by norm_num) hw.1
  constructor
  · intro h
    obtain ⟨t, ht, hsmall⟩ := small_slice hn r hz
    have hg := (he t y ht).2
    have hcard := (Nat.mul_le_mul_right (3 ^ 9) (forward_sum hl ht hy)).trans hsmall
    have hpos := Nat.mul_pos (h.add hg.1).card_pos (show 0 < 3 ^ 9 by positivity)
    refine ⟨card_pos.mp (hpos.trans_le hcard), ?_⟩
    have hout := loss_card (n + 9) hpos hcard
    rw [loss_lift hn] at hout
    exact drop_between (min_eq_left (Nat.le_add_right n 9)) h hg le_rfl hout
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
    have hin := loss_card (n + 9) h.card_pos hlarge
    rw [loss_lift hn] at hin
    exact drop_between (min_eq_right (Nat.le_add_right n 9)) ha hg hin
      (loss_card n hpos hback)

noncomputable def climb (n : ℕ) : ℝ := (14 / 9) * sqrt n

private theorem climb_step {n : ℕ} (hn : Window n) :
    climb (n + 9) - climb n ≤ 7 / sqrt n := by
  have hn' : 0 < n := lt_of_lt_of_le (by positivity) hn.1
  apply (le_div_iff₀ (by positivity : 0 < sqrt (n : ℝ))).2
  unfold climb
  push_cast
  have h₁ := sq_sqrt (show 0 ≤ (n : ℝ) by positivity)
  have h₂ := sq_sqrt (show 0 ≤ (n : ℝ) + 9 by positivity)
  nlinarith only [h₁, h₂, sq_nonneg (sqrt ((n : ℝ) + 9) - sqrt n)]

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

private theorem forward {q k : ℕ} {G : ℤ → Prop} {a : ℤ} (ha : ¬ (3 : ℤ) ∣ a)
    (base : (fiber q (Routes q G 0) a).Nonempty)
    (frac : loss q (fiber q (Routes q G 0) a).card ≤ 32)
    (hsize : ∀ i, i ≤ k → Window (q + 9 * i))
    (hstep : StepBounds) (hc : ∀ n, Window n → Each n)
    (hl : ∀ i, Link (q + 9 * i) (Routes q G i) (Routes q G (i + 1))) :
    ∀ i, i ≤ k →
    (fiber (q + 9 * i) (Routes q G i) a).Nonempty ∧
    (1 / 2 ≤ loss (q + 9 * i) (fiber (q + 9 * i) (Routes q G i) a).card →
      phi (loss (q + 9 * i) (fiber (q + 9 * i) (Routes q G i) a).card) +
        (climb (q + 9 * i) - climb q) ≤ phi 32) := by
  intro i
  induction i with
  | zero =>
    intro _
    rw [Nat.mul_zero, Nat.add_zero]
    refine ⟨base, fun he => ?_⟩
    rw [sub_self, add_zero]
    exact phi_mono he frac
  | succ i ih =>
    intro hi
    have hs := hsize i (Nat.le_of_succ_le hi)
    obtain ⟨h0, h1⟩ := ih (Nat.le_of_succ_le hi)
    obtain ⟨h2, hd⟩ := (hstep hs (hc _ hs) (hl i) ha ha).1 h0
    rw [show q + 9 * (i + 1) = q + 9 * i + 9 by ring]
    refine ⟨h2, fun he => ?_⟩
    have hj := hd.2 he
    rw [min_eq_left (Nat.cast_le.mpr (Nat.le_add_right _ _))] at hj
    linarith only [climb_step hs, hj, h1 (he.trans hd.1)]

private theorem backward {q k : ℕ} {G : ℤ → Prop} {a : ℤ} (ha : ¬ (3 : ℤ) ∣ a)
    (hsize : ∀ i, i ≤ k → Window (q + 9 * i))
    (hstep : StepBounds) (hc : ∀ n, Window n → Each n)
    (hl : ∀ i, Link (q + 9 * i) (Routes q G i) (Routes q G (i + 1)))
    (j : ℕ) :
    ∀ i, j < i → i ≤ k → ∀ z : ℤ, ¬ (3 : ℤ) ∣ z →
    (fiber (q + 9 * i) (fun x => ¬ Routes q G i x) z).Nonempty →
    (fiber (q + 9 * j) (fun x => ¬ Routes q G j x) a).Nonempty ∧
    (1 / 2 ≤ loss (q + 9 * j) (fiber (q + 9 * j) (fun x => ¬ Routes q G j x) a).card →
      1 / 2 ≤ loss (q + 9 * i) (fiber (q + 9 * i) (fun x => ¬ Routes q G i x) z).card ∧
      phi (loss (q + 9 * j) (fiber (q + 9 * j) (fun x => ¬ Routes q G j x) a).card) +
        (climb (q + 9 * i) - climb (q + 9 * j)) ≤
      phi (loss (q + 9 * i) (fiber (q + 9 * i) (fun x => ¬ Routes q G i x) z).card)) := by
  intro i
  induction i with
  | zero => intro hi; exact (Nat.not_lt_zero _ hi).elim
  | succ i ih =>
    intro hji hi z hz h0
    have hs := hsize i (Nat.le_of_succ_le hi)
    rw [show q + 9 * (i + 1) = q + 9 * i + 9 by ring] at h0 ⊢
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

def Endpoint (q j k : ℕ) : Prop :=
  phi 32 - phi (1 / 2) < climb (q + 9 * j) - climb q ∧
  phi (log (P (q + 9 * k) : ℝ)) - phi (1 / 2) < climb (q + 9 * k) - climb (q + 9 * j)

/-- Meeting inside the same fiber forces the initial unit to reach the target set. -/
theorem reach {q j k : ℕ} (G : ℤ → Prop) {a : ℤ} (ha : ¬ (3 : ℤ) ∣ a)
    (base : (fiber q (Routes q G 0) a).Nonempty)
    (frac : loss q (fiber q (Routes q G 0) a).card ≤ 32)
    (hj : j < k) (hep : Endpoint q j k)
    (hsize : ∀ i, i ≤ k → Window (q + 9 * i))
    (hc : ∀ n, Window n → Each n)
    (hl : ∀ i, Link (q + 9 * i) (Routes q G i) (Routes q G (i + 1))) :
    Routes q G k 1 := by
  obtain ⟨hsmall, hlarge⟩ := hep
  obtain ⟨hpos, hle⟩ := forward ha base frac hsize stepBounds hc hl j hj.le
  have hgood := majority hpos.card_pos (n := q + 9 * j) (by
    apply lt_of_not_ge
    intro he
    have hphi := phi_mono le_rfl he
    have hf := hle he
    linarith only [hsmall, hphi, hf])
  by_contra hbad
  have hf : (fiber (q + 9 * k) (fun x => ¬ Routes q G k x) 1).Nonempty := by
    classical
    refine ⟨0, ?_⟩
    simpa [fiber] using hbad
  obtain ⟨hbp, hbl⟩ := backward ha hsize stepBounds hc hl j k hj le_rfl 1 (by norm_num) hf
  have hbad' := majority hbp.card_pos (n := q + 9 * j) (by
    apply lt_of_not_ge
    intro he
    obtain ⟨h0, h1⟩ := hbl he
    have h2 := phi_mono h0 (singleton_loss hf)
    have hphi := phi_mono le_rfl he
    linarith only [hlarge, hphi, h1, h2])
  have ht := fiber_compl (q + 9 * j) (Routes q G j) a
  omega

end NineRoute
