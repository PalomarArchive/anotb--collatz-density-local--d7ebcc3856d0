module

public import Level.Five.ClassWordCongr
import Mathlib.Tactic.Ring

/-!
# Recovering binary words and their paths from integers

The low bit of the cleared numerator is the last step of the word.
Removing that step recovers both the preceding numerator and the
preceding positive path. The reconstruction applies to any path
relation with the three indicated closure properties.
-/

@[expose] public section
namespace FourRoute

/-- Appending one step doubles the previous numerator and adds
a power of three exactly when that step is odd. -/
theorem classNum_snoc (w : List Bool) (b : Bool) :
    classNum (w ++ [b]) = classNum w * 2 + if b then 3 ^ w.count true else 0 := by
  induction w with
  | nil => cases b <;> simp [classNum]
  | cons a w ih =>
    cases a <;> cases b <;> simp [classNum, ih, pow_succ] <;> ring

private theorem classNum_last (w : List Bool) (b : Bool) :
    classNum (w ++ [b]) % 2 = if b then 1 else 0 := by
  have h3 : 3 ^ w.count true % 2 = 1 := by rw [Nat.pow_mod]; simp
  cases b <;> simp [classNum_snoc, Nat.add_mod, h3]

/-- Recover the word from its length, odd count and cleared numerator. -/
theorem classNum_inj {u v : List Bool} (hl : u.length = v.length)
    (ho : u.count true = v.count true) (hn : classNum u = classNum v) : u = v := by
  induction u using List.reverseRecOn generalizing v with
  | nil => simpa [eq_comm] using hl
  | append_singleton w b ih =>
    rcases List.eq_nil_or_concat' v with rfl | ⟨z, c, rfl⟩
    · simp at hl
    simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at hl
    have hb := congrArg (· % 2) hn
    rw [classNum_last, classNum_last] at hb
    have hbc : b = c := by cases b <;> cases c <;> simp_all only [Bool.false_eq_true,
      ↓reduceIte, zero_ne_one, one_ne_zero]
    subst c
    rw [List.count_append, List.count_append, Nat.add_right_cancel_iff] at ho
    rw [classNum_snoc, classNum_snoc, ho] at hn
    have hnum : classNum w = classNum z := by omega
    rw [ih hl ho hnum]

/-- Packing for words with fixed count and an unwrapped numerator. -/
theorem classResidue_inj_num {d k a : ℕ} (hsize : 2 ^ (2 * d) < 3 ^ (d + k))
    {u w : List Bool} (lu : u.length = 2 * d) (du : u.count true = d)
    (ou : classNum u < 2 ^ (2 * d)) (lw : w.length = 2 * d) (dw : w.count true = d)
    (ow : classNum w < 2 ^ (2 * d))
    (he : classResidue d k a u = classResidue d k a w) : u = w :=
  classNum_inj (lu.trans lw.symm) (du.trans dw.symm)
    (classResidue_num_eq (ou.trans hsize) (ow.trans hsize) he)

/-- A power of three is odd, so division by two can be made on the
source coordinate while removing a binary digit from the equation. -/
private theorem recover_half {s v t d k : ℕ}
    (h : 2 ^ (s + 1) * v = t * 2 + 3 ^ d * k) :
    ∃ y : ℕ, k = 2 * y ∧ 2 ^ s * v = t + 3 ^ d * y := by
  rw [pow_succ, mul_right_comm] at h
  have hdiv : 2 ∣ 3 ^ d * k := by omega
  have hodd : ¬ 2 ∣ 3 ^ d := fun h3 =>
    (show ¬ (2 : ℕ) ∣ 3 by decide) (Nat.prime_two.dvd_of_dvd_pow h3)
  obtain ⟨y, hy⟩ := (Nat.prime_two.dvd_mul.mp hdiv).resolve_left hodd
  refine ⟨y, hy, ?_⟩
  rw [hy, mul_left_comm (3 ^ d)] at h
  omega

theorem classNum_trace (R : ℕ → ℕ → ℕ → ℕ → Prop)
    (hr : ∀ {v}, 0 < v → R v v 0 0)
    (hf : ∀ {v y r E}, R v y r E → R v (2 * y) r (E + 1))
    (ht : ∀ {v y x r E}, R v y r E → Odd x → 3 * x + 1 = 2 * y →
      R v x (r + 1) (E + 1))
    {v x : ℕ} {w : List Bool} (hv : 0 < v)
    (he : 2 ^ w.length * v = classNum w + 3 ^ w.count true * x) :
    R v x (w.count true) w.length ∧ (w.getLast? = some true → Odd x) := by
  induction w using List.reverseRecOn generalizing x with
  | nil =>
    simp only [List.length_nil, List.count_nil, classNum, pow_zero, one_mul, zero_add] at he
    subst x
    exact ⟨hr hv, by simp⟩
  | append_singleton u b ih =>
    rw [List.length_append, List.length_singleton, classNum_snoc, List.count_append] at he
    cases b
    · have h : 2 ^ (u.length + 1) * v = classNum u * 2 + 3 ^ u.count true * x := by
        simpa using he
      obtain ⟨y, hy, he'⟩ := recover_half h
      refine ⟨?_, by simp⟩
      rw [hy]
      simpa [List.count_append] using hf (ih he').1
    · have h : 2 ^ (u.length + 1) * v = classNum u * 2 + 3 ^ u.count true * (3 * x + 1) := by
        rw [he]
        simp [pow_succ]
        ring
      obtain ⟨y, hy, he'⟩ := recover_half h
      have ho : Odd x := by rw [Nat.odd_iff]; omega
      exact ⟨by simpa [List.count_append] using ht (ih he').1 ho hy, fun _ => ho⟩

/-- The class condition realizes the desired residue by exactly d odd
departures and 2d halvings in any relation containing the binary steps. -/
theorem classResidue_trace_num (R : ℕ → ℕ → ℕ → ℕ → Prop)
    (hr : ∀ {v}, 0 < v → R v v 0 0)
    (hf : ∀ {v y r E}, R v y r E → R v (2 * y) r (E + 1))
    (ht : ∀ {v y x r E}, R v y r E → Odd x → 3 * x + 1 = 2 * y →
      R v x (r + 1) (E + 1))
    {d k a v : ℕ} {w : List Bool} (lw : w.length = 2 * d) (dw : w.count true = d)
    (hw : w.getLast? = some true) (ow : classNum w < 2 ^ (2 * d)) (hv : 0 < v)
    (he : (v : ZMod (3 ^ (d + k))) = classResidue d k a w) :
    ∃ x : ℕ, Odd x ∧ R v x d (2 * d) ∧ (x : ZMod (3 ^ k)) = (a : ZMod (3 ^ k)) := by
  obtain ⟨x, hx, ha⟩ := classResidue_lift_num ow hv he
  have hword : 2 ^ w.length * v = classNum w + 3 ^ w.count true * x := by
    rwa [lw, dw]
  obtain ⟨hp, ho⟩ := classNum_trace R hr hf ht hv hword
  exact ⟨x, ho hw, by rwa [lw, dw] at hp, ha⟩

end FourRoute
end
