module

public import Level.Five.BlockDefs

/-!
# Joining positive inverse paths

The trace counts every halving, including pure doublings at either end
of a block. Taking the odd part at both endpoints makes the accelerated
clock compose across a boundary at an even integer.
-/

@[expose] public section
namespace FourRoute

open CollatzPosDens.Level.FixedTime

variable {u v w r E r' E' : ℕ}

theorem Trace.pos (h : Trace u v r E) : 0 < v := by
  induction h with
  | refl hu => exact hu
  | doubles _ _ ih => exact Nat.mul_pos (by positivity) ih
  | letter _ _ ht _ _ => exact ht.pos

theorem Trace.trans (h : Trace u v r E) (h' : Trace v w r' E') :
    Trace u w (r + r') (E + E') := by
  induction h' with
  | refl => exact h
  | doubles _ d ih =>
    rw [← Nat.add_assoc E]
    exact ih.doubles d
  | letter _ hd ht he ih =>
    rw [← Nat.add_assoc E]
    exact ih.letter hd ht he

theorem Trace.bounds (h : Trace u v r E) :
    2 ^ E * u ≤ 4 ^ r * v ∧ v ≤ 2 ^ E * u := by
  induction h with
  | refl => simp
  | @doubles v r E p d ih =>
    rw [Nat.add_comm E d, pow_add, mul_assoc, mul_left_comm (4 ^ r)]
    exact ⟨Nat.mul_le_mul_left _ ih.1, Nat.mul_le_mul_left _ ih.2⟩
  | @letter v r E d t p hd ht he ih =>
    rw [Nat.add_comm E d, pow_add, mul_assoc, pow_succ, mul_assoc]
    constructor
    · calc
        _ ≤ 2 ^ d * (4 ^ r * v) := Nat.mul_le_mul_left _ ih.1
        _ = 4 ^ r * (3 * t + 1) := by rw [he, mul_left_comm]
        _ ≤ _ := Nat.mul_le_mul_left _ (by have := ht.pos; omega)
    · calc
        t ≤ 3 * t + 1 := by omega
        _ = 2 ^ d * v := he
        _ ≤ _ := Nat.mul_le_mul_left _ ih.2

theorem Trace.lower (h : Trace u v r E) (he : 2 * r ≤ E) :
    2 ^ (E - 2 * r) * u ≤ v := by
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 4 ^ r)
  calc
    _ = 2 ^ E * u := by
      rw [show (4 : ℕ) ^ r = 2 ^ (2 * r) by rw [pow_mul]; norm_num,
        ← mul_assoc, ← pow_add, Nat.add_sub_of_le he]
    _ ≤ _ := h.bounds.1

private theorem ordinary_double (d v : ℕ) : collatz^[d] (2 ^ d * v) = v := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Function.iterate_succ_apply, pow_succ', mul_assoc, collatz_two_mul, ih]

theorem Trace.ordinary (h : Trace u v r E) : collatz^[r + E] v = u := by
  induction h with
  | refl => rfl
  | @doubles v r E p d ih =>
    rw [← Nat.add_assoc, Function.iterate_add_apply, ordinary_double, ih]
  | @letter v r E d t p hd ht he ih =>
    have ht' : collatz t = 2 ^ d * v := by
      rw [collatz, ite_eq_right (by rw [Nat.odd_iff.mp ht]; decide), he]
    rw [show r + 1 + (E + d) = r + E + (d + 1) by omega,
      Function.iterate_add_apply, Function.iterate_succ_apply, ht', ordinary_double, ih]

private theorem oddPart_pow_mul (d : ℕ) (hv : 0 < v) :
    oddPart (2 ^ d * v) = oddPart v := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ', mul_assoc, oddPart_two_mul (by positivity), ih]

theorem Trace.oddPart_accel (h : Trace u v r E) :
    collatzAccel^[r] (oddPart v) = oddPart u := by
  induction h with
  | refl => rfl
  | doubles p d ih => rw [oddPart_pow_mul d p.pos, ih]
  | @letter v r E d t p hd ht he ih =>
    rw [oddPart_of_odd ht, Function.iterate_succ_apply,
      collatzAccel_eq_oddPart, he, oddPart_pow_mul d p.pos, ih]

theorem Trace.accel (h : Trace u v r E) (hu : Odd u) (hv : Odd v) :
    collatzAccel^[r] v = u := by
  simpa only [oddPart_of_odd hv, oddPart_of_odd hu] using h.oddPart_accel

/-- The input to a single inverse letter need only be positive. -/
theorem pred_of_dvd {d : ℕ} (hu : 0 < u) (hd : 1 ≤ d)
    (h : (3 : ℤ) ∣ 2 ^ d * u - 1) :
    ∃ v : ℕ, 3 * v + 1 = 2 ^ d * u ∧ Odd v := by
  have hp : 1 ≤ 2 ^ d * u := Nat.mul_pos (by positivity) hu
  have he : Even (2 ^ d * u) := (Nat.even_pow.mpr ⟨even_two, by omega⟩).mul_right _
  have hn : 3 ∣ 2 ^ d * u - 1 := by
    have hc : ((2 ^ d * u - 1 : ℕ) : ℤ) = 2 ^ d * u - 1 := by
      rw [Nat.cast_sub hp]
      push_cast
      ring
    rw [← hc] at h
    exact_mod_cast h
  obtain ⟨v, hv⟩ := hn
  have ho : Odd (3 * v) := by
    rw [← hv]
    exact Nat.Even.sub_odd hp he odd_one
  exact ⟨v, by omega, (Nat.odd_mul.mp ho).2⟩

end FourRoute
end
