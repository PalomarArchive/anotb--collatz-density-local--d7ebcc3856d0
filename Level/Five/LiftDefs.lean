module

public import Level.Five.Block

/-!
# Deficit bounds at a prescribed precision and cost

The budget e excludes the last inverse letter of exponent one.
A nonzero ternary digit is represented by an arbitrary integer prime
to three. For failure sets an empty fiber satisfies every lower bound.
-/

@[expose] public section

namespace FourRoute

open Finset Real
open Route (P fiber loss)

/-- Reach G from every positive representative with the prescribed costs. -/
def Can (q : ℕ) (G : ℕ → Prop) (n e : ℕ) : ℤ → Prop :=
  Trace.Reaches n (n - q) (e + 1) G

def GoodAt (q : ℕ) (G : ℕ → Prop) (n e : ℕ) (d : ℝ) (y : ℤ) : Prop :=
  (fiber n (Can q G n e) y).Nonempty ∧ loss n (fiber n (Can q G n e) y).card ≤ d

/-- Start with one digit. By the turn the bound holds for both digits. -/
def Good (q : ℕ) (G : ℕ → Prop) (n e d : ℕ) : Prop :=
  q < n ∧
  (∃ y : ℤ, ¬ (3 : ℤ) ∣ y ∧ GoodAt q G n e ((d : ℝ) / 1000) y) ∧
  (d ≤ 690 → ∀ y : ℤ, ¬ (3 : ℤ) ∣ y → GoodAt q G n e ((d : ℝ) / 1000) y)

def BadReal (q : ℕ) (G : ℕ → Prop) (n e : ℕ) (d : ℝ) : Prop :=
  q < n ∧ ∀ y : ℤ, ¬ (3 : ℤ) ∣ y →
    (fiber n (fun x => ¬ Can q G n e x) y).Nonempty →
    d ≤ loss n (fiber n (fun x => ¬ Can q G n e x) y).card

def Bad (q : ℕ) (G : ℕ → Prop) (n e d : ℕ) : Prop :=
  BadReal q G n e ((d : ℝ) / 1000)

theorem can_link {q n : ℕ} (hq : q < n) (G : ℕ → Prop) (e D : ℕ) :
    Link n D (Can q G n e) (Can q G (n + 4) (e + D)) := by
  unfold Can
  rw [show n + 4 - q = 4 + (n - q) by omega, show e + D + 1 = D + (e + 1) by omega]
  exact Trace.reaches_link (by omega) D (n - q) (e + 1) G

theorem BadReal.mono {q n e : ℕ} {G : ℕ → Prop} {d d' : ℝ}
    (h : BadReal q G n e d) (hd : d' ≤ d) : BadReal q G n e d' :=
  ⟨h.1, fun y hy hne => hd.trans (h.2 y hy hne)⟩

/-- No nonempty failure fiber can have deficit above the singleton deficit. -/
theorem BadReal.can {q n e : ℕ} {G : ℕ → Prop} {d : ℝ}
    (h : BadReal q G n e d) (hd : log (P n : ℝ) < d)
    {y : ℤ} (hy : ¬ (3 : ℤ) ∣ y) : Can q G n e y := by
  classical
  by_contra he
  have hne : (fiber n (fun x => ¬ Can q G n e x) y).Nonempty := by
    refine ⟨0, ?_⟩
    simp [fiber, he]
  have hc : (1 : ℝ) ≤ (fiber n (fun x => ¬ Can q G n e x) y).card := by
    exact_mod_cast (show 1 ≤ _ from hne.card_pos)
  have hp : (0 : ℝ) < P n := by unfold P; positivity
  exact hd.not_ge ((h.2 y hy hne).trans
    (log_le_log (div_pos hp (zero_lt_one.trans_le hc)) (div_le_self hp.le hc)))

end FourRoute
end
