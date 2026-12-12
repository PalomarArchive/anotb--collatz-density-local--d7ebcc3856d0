module

public import Level.Five.SweepBudget
public import Level.Five.LiftPad
public import Level.Five.Interval

/-!
# Laws on the complement of the reachable classes

Uniform input identifies the initial set deficit with the entropy
deficit. At the stopping time we only need the inequality in the
opposite direction, valid for any supported law.
-/

@[expose] public section
namespace FourRoute.Sweep
open Finset Real
open Route (P fiber loss)

section
variable {α : Type*} [DecidableEq α]

private noncomputable def flat (A : Finset α) (x : α) : ℝ :=
  if x ∈ A then (A.card : ℝ)⁻¹ else 0

private theorem flat_nonneg (A : Finset α) (x : α) : 0 ≤ flat A x := by
  unfold flat
  split <;> positivity

private theorem flat_pos {A : Finset α} (ha : A.Nonempty) (x : α) :
    0 < flat A x ↔ x ∈ A := by
  have hc := ha.card_pos
  by_cases h : x ∈ A
  · simp only [flat, h, ite_true]
    exact iff_of_true (by positivity) trivial
  · simp [flat, h]

variable [Fintype α]

private theorem flat_sum {A : Finset α} (ha : A.Nonempty) : ∑ x, flat A x = 1 := by
  have hc : (A.card : ℝ) ≠ 0 := by exact_mod_cast ha.card_pos.ne'
  simp only [flat, ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul,
    mul_inv_cancel₀ hc]

private theorem flat_cross {p : α → ℝ} {A : Finset α}
    (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1) (hpa : ∀ x, 0 < p x → x ∈ A) :
    (∑ x, -p x * log (flat A x)) = log A.card := by
  calc
    _ = ∑ x, -p x * log (A.card : ℝ)⁻¹ := by
      refine sum_congr rfl fun x _ => ?_
      rcases (hp x).eq_or_lt with h | h
      · simp [← h]
      · simp only [flat, hpa x h, ite_true]
    _ = _ := by rw [← sum_mul, sum_neg_distrib, hs, log_inv]; ring

private theorem flat_ent {A : Finset α} (ha : A.Nonempty) : ent (flat A) = log A.card := by
  simpa only [ent, negMulLog_def] using
    flat_cross (flat_nonneg A) (flat_sum ha) (fun x => (flat_pos ha x).mp)

omit [DecidableEq α] in
private theorem ent_on {p : α → ℝ} {A : Finset α}
    (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1) (hpa : ∀ x, 0 < p x → x ∈ A) :
    A.Nonempty ∧ ent p ≤ log A.card := by
  classical
  have ha : A.Nonempty := by
    by_contra he
    have h : ∑ x, p x ≤ 0 := sum_nonpos fun x _ => le_of_not_gt fun hx =>
      he ⟨x, hpa x hx⟩
    exact one_pos.not_ge (hs.symm.le.trans h)
  exact ⟨ha, (ent_le_cross hp hs (flat_nonneg A) (flat_sum ha).le
    (fun x hx => (flat_pos ha x).mpr (hpa x hx))).trans_eq (flat_cross hp hs hpa)⟩

end

noncomputable def deficit {n : ℕ} (p : ZMod (P n) → ℝ) : ℝ := log (P n) - ent p

/-- The input digit and the law may depend on the stage. The remaining
duration does not depend on the sampled state. -/
def Laws (q : ℕ) (G : ℕ → Prop) : State :=
  fun n e M u f => ∃ (y : ℤ) (p : ZMod (P n) → ℝ), ¬ (3 : ℤ) ∣ y ∧
    (∀ x, 0 ≤ p x) ∧ (∑ x, p x = 1) ∧
    (∀ x, 0 < p x → ¬ Can q G n e (y + 3 * (x.val : ℤ))) ∧
    u = deficit p ∧ f = noise p M

private theorem loss_eq {n : ℕ} {A : Finset (ZMod (P n))} (h : A.Nonempty) :
    loss n A.card = log (P n) - log A.card := by
  have hc := h.card_pos
  exact log_div (by unfold P; positivity) (by positivity)

theorem laws_initial {q n e : ℕ} {G : ℕ → Prop} {y : ℤ} (hy : ¬ (3 : ℤ) ∣ y)
    (ha : (fiber n (fun x => ¬ Can q G n e x) y).Nonempty) :
    ∃ f ≤ 208, Laws q G n e (2 ^ 300)
      (loss n (fiber n (fun x => ¬ Can q G n e x) y).card) f := by
  let A := fiber n (fun x => ¬ Can q G n e x) y
  refine ⟨noise (flat A) (2 ^ 300), ?_, y, flat A, hy, flat_nonneg A, flat_sum ha,
    fun x hx => fiber_at.mp ((flat_pos ha x).mp hx), ?_, rfl⟩
  · exact noise_start (flat_nonneg A) (flat_sum ha)
  · rw [deficit, loss_eq ha, flat_ent (show A.Nonempty from ha)]

theorem laws_terminal {q n e : ℕ} {G : ℕ → Prop} {d : ℝ}
    (h : BadReal q G n e d) : Terminal (Laws q G) n e d := by
  intro k b M v g _ hcost hM hs
  obtain ⟨y, p, hy, hp, hsum, hbad, rfl, rfl⟩ := hs
  obtain ⟨ha, hle⟩ := ent_on (A := fiber (n + 4 * k) (fun x => ¬ Can q G (n + 4 * k) b x) y)
    hp hsum (fun x hx => fiber_at.mpr (hbad x hx))
  have hb := h.pad (k := k) (D := b - e) (by omega)
  rw [show e + (b - e) = b by omega] at hb
  refine ⟨(hb.2 y hy ha).trans ?_, ?_⟩
  · rw [deficit, loss_eq ha]
    exact sub_le_sub_left hle _
  · exact noise_terminal hp hsum hM

theorem step_of_extend {q : ℕ} {G : ℕ → Prop} (hx : Extend (Laws q G) q) :
    Step (BadReal q G) := by
  intro n e d d' _ hN _ hdd h
  refine ⟨h.1.trans_le (by unfold after; omega), ?_⟩
  intro y hy ha
  obtain ⟨f, hf, hs⟩ := laws_initial hy ha
  exact hdd.trans (budget hx (laws_terminal h) h.1 hN hf hs)

end FourRoute.Sweep
end
