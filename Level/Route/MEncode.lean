module

public import Level.Route.MDefs
public import Level.Route.MLayout
public import Level.Route.Lead

/-!
# Completing layouts with a common baseline

After removing the fixed terminal term, each completed row lies in the
same nonnegative interval. Its new leading power vanishes in the binary
congruence. Subtracting the zero-mark layout cancels the common offset.
-/

@[expose] public section
namespace Route.Moment

open Finset
open scoped Pointwise

private theorem room {n : ℕ} (hn : Window n) :
    bits n + 60 + period < 4 * n := by
  have h := hn.1
  unfold bits width Route.w period
  omega

private theorem entry {L e : ℕ} {a : ℕ → ℕ} (he : e ≤ L)
    (ha : ∀ j < 60, a (j + 1) ≤ L) :
    0 ≤ (2 : ℤ) ^ e + (tail a - 3 ^ 61) ∧
      (2 : ℤ) ^ e + (tail a - 3 ^ 61) ≤ 2 ^ (L + 128) := by
  have hs : (∑ j ∈ range 60, (3 : ℤ) ^ (j + 1) * 2 ^ a (j + 1)) ≤
      60 * (3 ^ 61 * (2 : ℤ) ^ L) := by
    calc
      _ ≤ ∑ _j ∈ range 60, (3 : ℤ) ^ 61 * 2 ^ L := by
        refine sum_le_sum fun j hj => ?_
        have hj' := mem_range.mp hj
        exact mul_le_mul (pow_le_pow_right₀ (by norm_num) (by omega : j + 1 ≤ 61))
          (pow_le_pow_right₀ (by norm_num) (ha j hj')) (by positivity) (by positivity)
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_ofNat]
  have hx : (2 : ℤ) ^ e ≤ 2 ^ L := pow_le_pow_right₀ (by norm_num) he
  have hy : (1 : ℤ) ≤ 2 ^ L := one_le_pow₀ (by norm_num)
  rw [tail, add_sub_cancel_right]
  constructor
  · exact add_nonneg (by positivity) (sum_nonneg fun _ _ => by positivity)
  · rw [pow_add]
    linarith only [hs, hx, hy]

private def value (n : ℕ) (z y v : ℤ) : ℤ :=
  base n z y - 3 ^ 61 - Q * v

private theorem complete (hl : Layout) {n : ℕ} (hn : Window n)
    {z : ℤ} (hz : ¬ (3 : ℤ) ∣ z) (y : ℤ) {j r : ℕ} (hj : j ≤ r)
    {w : ℤ} (hw : Marks coeff (bits n) j w) :
    ∃ v : ℕ → ℤ,
      (∀ i < numRows r, (v i : ZMod (P n)) ∈ shifts n z y ∧
         0 ≤ value n z y (v i) ∧ value n z y (v i) ≤ (2 : ℤ) ^ (bits n + period + 200)) ∧
      (∑ i ∈ range (numRows r), value n z y (v i)) ≡
        6 * w [ZMOD (2 : ℤ) ^ (bits n + 1)] := by
  classical
  obtain ⟨a, ha, hsum⟩ := hl (bits n) r j hj w hw
  have hrow : ∀ i < numRows r, ∃ v : ℤ, (v : ZMod (P n)) ∈ shifts n z y ∧
      (0 ≤ value n z y v ∧ value n z y v ≤ (2 : ℤ) ^ (bits n + period + 200)) ∧
      (2 : ℤ) ^ (bits n + 1) ∣ value n z y v - (tail (a i) - 3 ^ 61) := by
    intro i hi
    obtain ⟨h1, hp, hm, hmax⟩ := ha i hi
    obtain ⟨e, he, he', v, hv, hmem⟩ :=
      lead_word hz y (a i) (bits n + 60) h1 hp hm (room hn)
    have hval : value n z y v = 2 ^ e + (tail (a i) - 3 ^ 61) := by
      unfold value
      rw [← hv]
      abel
    refine ⟨v, hmem, ?_, ?_⟩
    · rw [hval]
      have hb := entry (a := a i) he' (fun k hk =>
        (hmax k hk).trans (Nat.le_add_right _ _))
      exact ⟨hb.1, hb.2.trans (pow_le_pow_right₀ (by norm_num) (by omega))⟩
    · rw [hval, add_sub_cancel_right]
      exact pow_dvd_pow _ ((Nat.succ_le_succ (Nat.le_add_right _ 60)).trans he)
  choose! v hv using hrow
  refine ⟨v, fun i hi => ⟨(hv i hi).1, (hv i hi).2.1⟩, ?_⟩
  refine Int.ModEq.trans ?_ hsum
  symm
  rw [Int.modEq_iff_dvd, ← sum_sub_distrib]
  exact dvd_sum fun i hi => (hv i (mem_range.mp hi)).2.2

private theorem mem_sum {G : Type} [AddCommGroup G] [DecidableEq G]
    (T : Finset G) (v : ℕ → G) {k : ℕ} (h : ∀ i < k, v i ∈ T) :
    (∑ i ∈ range k, v i) ∈ k • T := by
  induction k with
  | zero =>
    rw [range_zero, sum_empty, zero_nsmul]
    exact zero_mem_zero
  | succ k ih =>
    rw [sum_range_succ, succ_nsmul]
    exact Finset.add_mem_add (ih fun i hi => h i (Nat.lt_succ_of_lt hi)) (h k k.lt_succ_self)

private theorem diff_bound {x y B : ℤ}
    (hx : 0 ≤ x ∧ x ≤ B) (hy : 0 ≤ y ∧ y ≤ B) :
    |x - y| ≤ B := by
  rw [abs_le]
  omega

private theorem no_marks (m : ℕ) : Marks coeff m 0 0 := by
  refine ⟨fun _ => 0, ?_, ?_, ?_⟩
  · intro i hi
    omega
  · intro i j hij hj
    omega
  · rw [range_zero, sum_empty]

/-- A zero-mark completion fixes an offset for every shorter marked layout. -/
theorem encodes (hl : Layout) {n : ℕ} (hn : Window n) {z : ℤ} (hz : ¬ (3 : ℤ) ∣ z)
    (y : ℤ) : Encodes n (shifts n z y) := by
  constructor
  · obtain ⟨v, hv, _⟩ := complete hl hn hz y (Nat.zero_le 1) (no_marks (bits n))
    exact ⟨_, (hv 0 (by norm_num [numRows])).1⟩
  intro r _hr
  obtain ⟨u, hu, hzero⟩ := complete hl hn hz y (Nat.zero_le r) (no_marks (bits n))
  refine ⟨∑ i ∈ range (numRows r), u i, ?_⟩
  intro j hj w hw
  obtain ⟨v, hv, hmarks⟩ := complete hl hn hz y hj hw
  have hid : Q * ((∑ i ∈ range (numRows r), v i) - ∑ i ∈ range (numRows r), u i) =
      (∑ i ∈ range (numRows r), value n z y (u i)) -
        ∑ i ∈ range (numRows r), value n z y (v i) := by
    rw [mul_sub, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by unfold value; rw [sub_sub_sub_cancel_left]
  refine ⟨∑ i ∈ range (numRows r), v i, ?_, ?_, ?_⟩
  · rw [Int.cast_sum]
    exact mem_sum _ _ (fun i hi => (hv i hi).1)
  · rw [hid]
    have hd := hzero.sub hmarks
    rw [mul_zero, zero_sub, ← neg_mul] at hd
    exact hd
  · rw [hid, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _i ∈ range (numRows r), (2 : ℤ) ^ (bits n + period + 200) :=
          sum_le_sum fun i hi =>
            diff_bound (hu i (mem_range.mp hi)).2 (hv i (mem_range.mp hi)).2
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]

end Route.Moment
