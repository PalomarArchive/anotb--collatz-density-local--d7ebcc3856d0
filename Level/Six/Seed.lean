module

public import Level.Six.Endpoints
public import Level.Six.Growth
public import Level.Six.Encode

/-!
# A seed in a prescribed dense set of residues

Only one residue fiber modulo three is needed. The bound on the cardinality
is relative to that fiber, and the predicate is constant on classes modulo
the full ternary precision.
-/

@[expose] public section
namespace NineRoute

open Finset Real
open Route (P loss fiber)

theorem each (n : ℕ) (hn : Window n) : Each n := by
  intro z y hz
  have hg := grows hn (realizes_shifts hn hz y)
  exact ⟨hg, grows_neg hg⟩

def Stable (q : ℕ) (G : ℤ → Prop) : Prop :=
  ∀ x y : ℤ, x ≡ y [ZMOD (3 : ℤ) ^ q] → G y → G x

private lemma initial_loss (q k : ℕ) (hd : P q ≤ 2 ^ 45 * k) :
    0 < k ∧ loss q k ≤ 32 := by
  have hp : 0 < P q := by unfold P; positivity
  have hk : 0 < k := by
    by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn, mul_zero] at hd
    exact (not_le_of_gt hp) hd
  refine ⟨hk, ?_⟩
  have h : (P q : ℝ) / k ≤ 2 ^ 45 := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < k)).2
    exact_mod_cast hd
  unfold loss
  refine (log_le_log (by positivity) h).trans ?_
  rw [log_pow]
  norm_num
  linarith only [log_two_lt_d9]

private lemma zero_step {q : ℕ} (G : ℤ → Prop) (hG : Stable q G) (a : ℤ) :
    fiber q G a ⊆ fiber q (Routes q G 0) a := by
  classical
  intro u hu
  simp only [fiber, mem_filter, mem_univ, true_and] at hu ⊢
  intro v hv he
  simp only [mul_zero, add_zero] at he
  refine ⟨v, hv, ?_, hG _ _ he hu, ?_, ?_⟩ <;> simp

/-- A common number of blocks routes from 1 into every such dense target. -/
theorem route {q : ℕ} (hq : q = 504135000) (G : ℤ → Prop) (hG : Stable q G)
    {a : ℤ} (ha : ¬ (3 : ℤ) ∣ a) (hd : P q ≤ 2 ^ 45 * (fiber q G a).card) :
    Routes q G 621766500 1 := by
  have hsub := card_le_card (zero_step G hG a)
  obtain ⟨hk, hfr⟩ := initial_loss q _ (hd.trans (Nat.mul_le_mul_left _ hsub))
  exact reach G ha (card_pos.mp hk) hfr (by decide : 2240600 < 621766500)
    (endpoints hq rfl rfl)
    (fun i hi => ⟨by omega, by omega⟩) each
    (fun _ => route_step (by omega) G)

private theorem from_route {q i r : ℕ} {G : ℤ → Prop} (h : Routes q G i 1)
    (hr : 9 * i = r) (hlow : 10 ≤ 100000 * i)
    (hhigh : i * D (q + 9 * i) ≤ 24 * q ^ 2) :
    ∃ t : ℕ, Odd t ∧ G t ∧
      2 ^ 10 ≤ t ∧ t ≤ 2 ^ (24 * q ^ 2) ∧ collatzAccel^[r] t = 1 := by
  obtain ⟨t, ht, he, hg, hl, hu⟩ := h 1 (by decide) (by simp)
  rw [mul_one] at hl hu
  rw [hr] at he
  exact ⟨t, ht, hg, (Nat.pow_le_pow_right (by decide) hlow).trans hl,
    hu.trans (Nat.pow_le_pow_right (by decide) hhigh), he⟩

/-- Odd seed in the required fiber, with the height and step limits of the count. -/
theorem seed {q : ℕ} (hq : q = 504135000) (G : ℤ → Prop) (hG : Stable q G)
    {a : ℤ} (ha : ¬ (3 : ℤ) ∣ a) (hd : P q ≤ 2 ^ 45 * (fiber q G a).card) :
    ∃ t : ℕ, Odd t ∧ G t ∧
      2 ^ 10 ≤ t ∧ t ≤ 2 ^ (24 * q ^ 2) ∧ collatzAccel^[5595898500] t = 1 := by
  apply from_route (route hq G hG ha hd) (by decide) (by decide)
  rw [hq]
  unfold D
  norm_num

end NineRoute
