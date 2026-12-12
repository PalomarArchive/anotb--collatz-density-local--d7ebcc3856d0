module

public import Level.Five.BlockTrace
import Level.FormA.Path

/-!
# Integral reconstruction of the four-letter path

Remove one inverse letter at a time. The residual power of two is a
unit modulo three, so integrality at the end forces integrality at the
first step. At depth zero the remaining bits are all doublings.
-/

@[expose] public section
namespace FourRoute

open Route (P)

private def offset : ℕ → (ℕ → ℕ) → ℤ
  | 0, _ => 0
  | r + 1, u => 2 ^ u 1 + 3 * offset r (fun j => u (j + 1))

private theorem trace_of_eq (r : ℕ) (u : ℕ → ℕ) {a : ℕ} {v : ℤ}
    (ha : 0 < a) (hd : ∀ j < r, u (j + 1) < u j)
    (he : (2 : ℤ) ^ u 0 * a - offset r u = 3 ^ r * v) :
    ∃ t : ℕ, (t : ℤ) = v ∧ Trace a t r (u 0) := by
  induction r generalizing u a with
  | zero =>
    refine ⟨2 ^ u 0 * a, ?_, ?_⟩
    · simpa [offset] using he
    · simpa only [zero_add] using (Trace.refl ha).doubles (u 0)
  | succ r ih =>
    let d := u 0 - u 1
    have hlt := hd 0 (Nat.succ_pos _)
    have hd' : 1 ≤ d := Nat.sub_pos_of_lt hlt
    have hsum : u 1 + d = u 0 := Nat.add_sub_cancel' hlt.le
    have hf : (2 : ℤ) ^ u 1 * (2 ^ d * a - 1) =
        3 * (3 ^ r * v + offset r (fun j => u (j + 1))) := by
      rw [mul_sub, mul_one, ← mul_assoc, ← pow_add, hsum]
      rw [offset, pow_succ' (3 : ℤ) r] at he
      linear_combination he
    have h3 : (3 : ℤ) ∣ 2 ^ d * a - 1 := by
      have hm : (3 : ℤ) ∣ 2 ^ u 1 * (2 ^ d * a - 1) := ⟨_, hf⟩
      exact (Int.prime_three.dvd_or_dvd hm).resolve_left
        (CollatzPosDens.Level.DesignP.three_not_dvd_two_pow _)
    obtain ⟨y, hy, hyo⟩ := pred_of_dvd ha hd' h3
    have hz : (2 : ℤ) ^ d * a - 1 = 3 * y := by
      have h := congrArg (Nat.cast : ℕ → ℤ) hy
      push_cast at h
      linarith only [h]
    rw [hz, mul_left_comm] at hf
    have hrec : (2 : ℤ) ^ u 1 * y - offset r (fun j => u (j + 1)) = 3 ^ r * v :=
      sub_eq_of_eq_add (mul_left_cancel₀ (by norm_num : (3 : ℤ) ≠ 0) hf)
    obtain ⟨t, ht, hp⟩ := ih (fun j => u (j + 1)) hyo.pos
      (fun j hj => hd (j + 1) (Nat.succ_lt_succ hj)) hrec
    have hfirst : Trace a y 1 d := by
      simpa only [zero_add] using (Trace.refl ha).letter hd' hyo hy
    have h := hfirst.trans hp
    change Trace a t (1 + r) (d + u 1) at h
    rw [Nat.add_comm 1, Nat.add_comm d, hsum] at h
    exact ⟨t, ht, h⟩

/-- This includes b 3 trailing doublings after the fourth inverse letter. -/
theorem block {D a : ℕ} (ha : 0 < a) {b : ℕ → ℕ} (hb : Valid D b) {v : ℤ}
    (he : (2 : ℤ) ^ D * a - H b = 81 * v) :
    ∃ t : ℕ, (t : ℤ) = v ∧ Trace a t 4 D := by
  let u : ℕ → ℕ
    | 0 => D
    | i + 1 => b i
  have hdec : ∀ j < 4, u (j + 1) < u j := by
    rintro (_ | j) hj
    · exact hb.1
    · exact hb.2 j (Nat.lt_of_succ_lt_succ hj)
  have hoff : offset 4 u = H b := by
    change (2 : ℤ) ^ b 0 + 3 * (2 ^ b 1 + 3 * (2 ^ b 2 + 3 * (2 ^ b 3 + 3 * 0))) = H b
    unfold H tail
    ring
  apply trace_of_eq 4 u ha hdec
  rw [hoff]
  exact he

/-- One witness works for every integer lift of the high coordinate. -/
theorem IsShift.affine {D : ℕ} {z y t : ℤ} (ht : IsShift D z y t) :
    ∃ b : ℕ → ℕ, Valid D b ∧ ∀ A : ℤ, 2 ^ D * (z + Q * A) - H b =
      81 * (y + 3 * (2 ^ D * A + t)) := by
  obtain ⟨b, hb, h⟩ := ht
  refine ⟨b, hb, fun A => ?_⟩
  unfold base Q at h
  unfold Q
  linear_combination h

/-- Every allowed translation is realized for each positive representative
of the input, with four odd departures and exactly D halvings. -/
theorem block_trace {n D u : ℕ} {z y : ℤ} (hn : 1 ≤ n) (hu : 0 < u)
    (x t : ZMod (P n)) (ht : t ∈ shifts n D z y)
    (hin : (u : ℤ) ≡ z + Q * (x.val : ℤ) [ZMOD (3 : ℤ) ^ (n + 4)]) :
    ∃ v : ℕ, Trace u v 4 D ∧
      (v : ℤ) ≡ y + 3 * (((2 : ZMod (P n)) ^ D * x + t).val : ℤ) [ZMOD (3 : ℤ) ^ n] := by
  obtain ⟨a, ha, hat⟩ := mem_shifts.mp ht
  obtain ⟨b, hb, hf⟩ := ha.affine
  obtain ⟨c, hc⟩ := Int.modEq_iff_add_fac.mp hin.symm
  have hp : (3 : ℤ) ^ n = 3 * (P n : ℤ) := by
    unfold P
    push_cast
    rw [← pow_succ', Nat.sub_add_cancel hn]
  let A : ℤ := x.val + (P n : ℤ) * c
  have hA : (u : ℤ) = z + Q * A := by
    rw [hc, pow_add, hp]
    unfold Q A
    ring
  obtain ⟨v, hv, hpath⟩ := block hu hb (by rw [hA]; exact hf A :
    (2 : ℤ) ^ D * u - H b = 81 * (y + 3 * (2 ^ D * A + a)))
  let B := (2 : ZMod (P n)) ^ D * x + t
  have hB : ((2 ^ D * A + a : ℤ) : ZMod (P n)) = ((B.val : ℤ) : ZMod (P n)) := by
    simp [A, hat, B]
  have hm := (ZMod.intCast_eq_intCast_iff _ _ (P n)).mp hB
  refine ⟨v, hpath, ?_⟩
  rw [hv, hp]
  exact (hm.mul_left' (c := 3)).add_left y

end FourRoute
end
