module

public import Level.Dyadic.Bin

/-!
# Binary words in the dyadic character

Dividing the integer numerator by three to the power of the count makes
the last bit recoverable across all count classes. At depth r + 1, changing
the first bit of a word of that length translates its residue by 2^r.
-/

@[expose] public section
namespace CollatzLocal.Five.Kraw
open Finset CollatzLocal.Binary CollatzPosDens.Level.FixedTime

theorem sum_words_cons {α : Type*} [AddCommMonoid α] (n : ℕ) (f : BWord → α) :
    ∑ w ∈ allWords (n + 1), f w =
      (∑ w ∈ allWords n, f (false :: w)) + ∑ w ∈ allWords n, f (true :: w) := by
  have hi : Function.Injective (fun p : Bool × BWord => p.1 :: p.2) := by
    intro p q h
    simp only [List.cons.injEq] at h
    exact Prod.ext h.1 h.2
  rw [allWords, sum_image (fun _ _ _ _ he => hi he), sum_product, Fintype.sum_bool, add_comm]

theorem sum_words_append {α : Type*} [AddCommMonoid α] (m n : ℕ) (f : BWord → α) :
    ∑ w ∈ allWords (m + n), f w =
      ∑ u ∈ allWords m, ∑ v ∈ allWords n, f (u ++ v) := by
  induction m generalizing f with
  | zero => simp [allWords]
  | succ m ih =>
    rw [Nat.succ_add, sum_words_cons, sum_words_cons, ih, ih]
    simp only [List.cons_append]

theorem ones_mem {n : ℕ} {w : BWord} (hw : w ∈ allWords n) : ones w ∈ range (n + 1) :=
  mem_range_succ_iff.mpr ((ones_le_length _).trans_eq (mem_allWords.mp hw))

theorem sum_words_count (n : ℕ) (f : ℕ → ℝ) :
    ∑ w ∈ allWords n, f (ones w) =
      ∑ d ∈ range (n + 1), (n.choose d : ℝ) * f d := by
  rw [← sum_fiberwise_of_maps_to (s := allWords n) (g := ones) (t := range (n + 1))
    (fun _ hw => ones_mem hw)]
  refine sum_congr rfl fun d _ => ?_
  rw [sum_congr rfl (fun w hw => congrArg f (mem_filter.mp hw).2), sum_const, nsmul_eq_mul,
    bin_card]

theorem num_append (u v : BWord) :
    num (u ++ v) = num u * 2 ^ v.length + 3 ^ ones u * num v := by
  induction u with
  | nil => simp [num]
  | cons b u ih =>
    cases b <;> simp [num, ih, ones, pow_add, pow_succ]
    ring

private theorem num_snoc (w : BWord) (b : Bool) :
    num (w ++ [b]) = num w * 2 + if b then 3 ^ ones w else 0 := by
  cases b <;> simp [num_append, num]

private theorem parity (w : BWord) (b : Bool) (n : ℕ) :
    num (w ++ [b]) * 3 ^ n % 2 = if b then 1 else 0 := by
  have h (j : ℕ) : 3 ^ j % 2 = 1 := by rw [Nat.pow_mod]; simp
  rw [Nat.mul_mod, h, mul_one, Nat.mod_mod]
  cases b <;> simp [num_snoc, Nat.add_mod, h]

private theorem cross_snoc (w v : BWord) (b : Bool) :
    num (w ++ [b]) * 3 ^ ones (v ++ [b]) =
      (num w * 3 ^ ones v * 3 ^ ones [b]) * 2 +
        if b then 3 ^ (ones w + ones v + 1) else 0 := by
  rw [num_snoc, ones_append, pow_add]
  cases b <;> simp [ones, pow_succ, pow_add] <;> ring

private theorem cross_inj {u v : BWord} (he : u.length = v.length)
    (hn : num u * 3 ^ ones v ≡ num v * 3 ^ ones u [MOD 2 ^ u.length]) : u = v := by
  induction u using List.reverseRecOn generalizing v with
  | nil => simpa [eq_comm] using he
  | append_singleton w b ih =>
    rcases List.eq_nil_or_concat' v with rfl | ⟨z, c, rfl⟩
    · simp at he
    simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at he hn
    rw [pow_succ] at hn
    have hp := hn.of_dvd (dvd_mul_left 2 (2 ^ w.length))
    unfold Nat.ModEq at hp
    rw [parity, parity] at hp
    have hbc : b = c := by
      cases b <;> cases c <;> simp_all only [Bool.false_eq_true, ↓reduceIte,
        zero_ne_one, one_ne_zero]
    subst c
    rw [cross_snoc, cross_snoc, Nat.add_comm (ones z) (ones w)] at hn
    have hm := Nat.ModEq.mul_right_cancel' (by decide : 2 ≠ 0)
      (Nat.ModEq.add_right_cancel' _ hn)
    have h3 : Nat.Coprime (2 ^ w.length) (3 ^ ones [b]) :=
      ((show Nat.Coprime 2 3 by decide).pow_left _).pow_right _
    rw [ih he (Nat.ModEq.cancel_right_of_coprime h3 hm)]

theorem three_unit (h : ℕ) : IsUnit (3 : ZMod (2 ^ h)) := by
  simpa only [Nat.cast_ofNat] using (ZMod.isUnit_iff_coprime 3 (2 ^ h)).mpr
    ((show Nat.Coprime 3 2 by decide).pow_right h)

/-- The residue R of a word, in any dyadic modulus. -/
noncomputable def residue (h : ℕ) (w : BWord) : ZMod (2 ^ h) :=
  ((3 : ZMod (2 ^ h)) ^ ones w)⁻¹ * num w

theorem residue_num (h : ℕ) (w : BWord) :
    3 ^ ones w * residue h w = (num w : ZMod (2 ^ h)) := by
  rw [residue, ← mul_assoc, ZMod.mul_inv_of_unit _ ((three_unit h).pow _), one_mul]

/-- No two words of a fixed length have the same normalized residue. -/
theorem residue_inj (h : ℕ) : Set.InjOn (residue h) (allWords h) := by
  intro u hu v hv he
  have hul := mem_allWords.mp hu
  apply cross_inj (hul.trans (mem_allWords.mp hv).symm)
  rw [hul, ← ZMod.natCast_eq_natCast_iff]
  push_cast
  rw [← residue_num h u, ← residue_num h v, he]
  ring

/-- Earlier bits disappear modulo the length of the final block. -/
theorem residue_append (h : ℕ) (u v : BWord) (hv : v.length = h) :
    residue h (u ++ v) = residue h v := by
  apply ((three_unit h).pow (ones (u ++ v))).mul_left_cancel
  rw [residue_num, ones_append, pow_add, mul_assoc, residue_num, num_append, hv, Nat.cast_add,
    Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add]
  push_cast
  rfl

theorem residue_false (h : ℕ) (v : BWord) : residue h (false :: v) = residue h v := by
  simp [residue, num, ones]

private theorem twice_half (r : ℕ) : (2 : ZMod (2 ^ (r + 1))) * 2 ^ r = 0 := by
  rw [← pow_succ']
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using ZMod.natCast_self (2 ^ (r + 1))

private theorem three_half (r n : ℕ) : (3 : ZMod (2 ^ (r + 1))) ^ n * 2 ^ r = 2 ^ r := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ' (3 : ZMod (2 ^ (r + 1))), mul_assoc, ih,
      show (3 : ZMod (2 ^ (r + 1))) = 2 + 1 by norm_num,
      add_mul, twice_half, one_mul, zero_add]

theorem residue_true {r : ℕ} {v : BWord} (hv : v.length = r) :
    residue (r + 1) (true :: v) = residue (r + 1) v + 2 ^ r := by
  apply ((three_unit (r + 1)).pow (ones (true :: v))).mul_left_cancel
  rw [residue_num, num, hv, mul_add, three_half, show ones (true :: v) = ones v + 1 by simp [ones],
    pow_succ' (3 : ZMod (2 ^ (r + 1))), mul_assoc, residue_num]
  push_cast
  exact add_comm _ _

private theorem phase_half {r : ℕ} {x : ZMod (2 ^ (r + 1))} (hx : IsUnit x) :
    ZMod.stdAddChar (x * 2 ^ r) = -1 := by
  have hn : (2 : ZMod (2 ^ (r + 1))) ^ r ≠ 0 := by
    intro h
    have h' : ((2 ^ r : ℕ) : ZMod (2 ^ (r + 1))) = 0 := by simpa using h
    exact Nat.not_dvd_of_pos_of_lt (by positivity)
      (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self r))
      ((ZMod.natCast_eq_zero_iff _ _).mp h')
  have hs : ZMod.stdAddChar (x * 2 ^ r) ^ 2 = 1 := by
    rw [sq, ← AddChar.map_add_eq_mul, ← two_mul, mul_left_comm, twice_half, mul_zero,
      AddChar.map_zero_eq_one]
  refine (sq_eq_one_iff.mp hs).resolve_left fun h => hn ?_
  apply hx.mul_left_cancel
  rw [mul_zero]
  exact ZMod.injective_stdAddChar (h.trans (AddChar.map_zero_eq_one _).symm)

theorem phase_true {r : ℕ} {x : ZMod (2 ^ (r + 1))} (hx : IsUnit x)
    {v : BWord} (hv : v ∈ allWords r) :
    ZMod.stdAddChar (x * residue (r + 1) (true :: v)) =
      -ZMod.stdAddChar (x * residue (r + 1) v) := by
  rw [residue_true (mem_allWords.mp hv), mul_add, AddChar.map_add_eq_mul, phase_half hx,
    mul_neg_one]

end CollatzLocal.Five.Kraw
end
