module

public import Level.Five.BlockLayout

/-!
# Integer carries of a marked layout

Compare each marked row with the same row of a zero-mark layout.
The translation difference of one row is smaller than 2^(m+164),
because its cost range has width 40 times that quantity and Q = 243.
All reductions modulo powers of two precede the ternary reduction.
-/

@[expose] public section
namespace FourRoute

open Finset
open scoped Pointwise
open Route (P)
open Route.Moment (Marks)

def SumShift (L D : ℕ) (z y s : ℤ) : Prop :=
  ∃ v : ℕ → ℤ, (∀ i < L, IsShift D z y (v i)) ∧ ∑ i ∈ range L, v i = s

theorem SumShift.one {D : ℕ} {z y t : ℤ} (h : SumShift 1 D z y t) :
    IsShift D z y t := by
  obtain ⟨v, hv, rfl⟩ := h
  simpa using hv 0 (by decide)

theorem SumShift.mem {L D : ℕ} {z y t : ℤ} (h : SumShift L D z y t) (n : ℕ) :
    (t : ZMod (P n)) ∈ L • shifts n D z y := by
  obtain ⟨v, hv, rfl⟩ := h
  rw [Int.cast_sum]
  induction L with
  | zero =>
    rw [range_zero, sum_empty, zero_nsmul]
    exact Finset.zero_mem_zero
  | succ L ih =>
    rw [sum_range_succ, succ_nsmul]
    exact Finset.add_mem_add (ih fun i hi => hv i (Nat.lt_succ_of_lt hi))
      ((hv L L.lt_succ_self).mem n)

private theorem row_difference {m D : ℕ} {z y a b : ℤ}
    (ha : ShortShift m D z y a) (hb : ShortShift m D z y b) :
    |a - b| ≤ (2 : ℤ) ^ (m + 164) := by
  obtain ⟨_, ha0, ha1⟩ := ha
  obtain ⟨_, hb0, hb1⟩ := hb
  unfold rowCost Q at ha0 ha1 hb0 hb1
  rw [abs_le]
  omega

private theorem no_marks (m : ℕ) : Marks coeff m 0 0 := by
  refine ⟨fun _ => 0, ?_, ?_, ?_⟩
  · intro i hi
    omega
  · intro i j hij hj
    omega
  · rw [range_zero, sum_empty]

/-- The reference sum b is chosen before the marks or their positions. -/
theorem encode_rows {m D : ℕ} {z : ℤ} (hz : ¬ (3 : ℤ) ∣ z) (y : ℤ)
    (hD : m + 164 < D) (L : ℕ) :
    ∃ b : ℤ, SumShift L D z y b ∧ ∀ j ≤ 3 * L, ∀ w : ℤ, Marks coeff m j w →
      ∃ v : ℤ, SumShift L D z y v ∧ Q * (v - b) ≡ -w [ZMOD (2 : ℤ) ^ m] ∧
        |v - b| ≤ (L : ℤ) * 2 ^ (m + 164) := by
  obtain ⟨u, hu, hzero⟩ := layout hz y hD (Nat.zero_le (3 * L)) (no_marks m)
  refine ⟨∑ i ∈ range L, u i, ⟨u, fun i hi => (hu i hi).1, rfl⟩, ?_⟩
  intro j hj w hw
  obtain ⟨v, hv, hm⟩ := layout hz y hD hj hw
  refine ⟨∑ i ∈ range L, v i, ⟨v, fun i hi => (hv i hi).1, rfl⟩, ?_, ?_⟩
  · have hid : Q * ((∑ i ∈ range L, v i) - ∑ i ∈ range L, u i) =
        (∑ i ∈ range L, rowCost D z y (u i)) - ∑ i ∈ range L, rowCost D z y (v i) := by
      rw [mul_sub, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by unfold rowCost; ring
    rw [hid]
    simpa only [zero_sub] using hzero.sub hm
  · rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _i ∈ range L, (2 : ℤ) ^ (m + 164) :=
        sum_le_sum fun i hi => row_difference (hv i (mem_range.mp hi)) (hu i (mem_range.mp hi))
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]

private theorem carry_dvd {m : ℕ} {w a d : ℤ}
    (hw : w ≡ -243 * d [ZMOD (2 : ℤ) ^ m])
    (ha : Q * a ≡ -w [ZMOD (2 : ℤ) ^ m]) :
    (2 : ℤ) ^ m ∣ d - a := by
  have he : Q * a ≡ Q * d [ZMOD (2 : ℤ) ^ m] := by
    refine ha.trans ?_
    simpa only [Q, neg_mul, neg_neg] using hw.neg
  have hd := he.dvd
  rw [← mul_sub] at hd
  have hcop : IsCoprime ((2 : ℤ) ^ m) Q := by
    apply IsCoprime.pow_left
    exact ⟨-121, 1, by norm_num [Q]⟩
  exact hcop.dvd_of_dvd_mul_left hd

private theorem carry_bound {m L B x y : ℕ} {a c : ℤ} (hL : L + 1 < 2 ^ B)
    (hx : x < 2 ^ m) (hy : y < 2 ^ m) (ha : |a| ≤ (L : ℤ) * 2 ^ (m + 164))
    (hc : (y : ℤ) - x - a = 2 ^ m * c) :
    |c| < (2 : ℤ) ^ (B + 164) := by
  have hx' : (x : ℤ) < 2 ^ m := by exact_mod_cast hx
  have hy' : (y : ℤ) < 2 ^ m := by exact_mod_cast hy
  have hscale : (2 : ℤ) ^ m ≤ 2 ^ (m + 164) :=
    pow_le_pow_right₀ (by norm_num) (Nat.le_add_right _ _)
  have hsize : (L : ℤ) + 1 < 2 ^ B := by exact_mod_cast hL
  have h : |(y : ℤ) - x - a| ≤ ((L : ℤ) + 1) * 2 ^ (m + 164) := by
    rw [abs_le] at ha
    rw [abs_le, add_mul, one_mul]
    omega
  rw [hc, abs_mul, abs_of_pos (by positivity : (0 : ℤ) < 2 ^ m)] at h
  apply lt_of_mul_lt_mul_left _ (by positivity : (0 : ℤ) ≤ 2 ^ m)
  refine lt_of_le_of_lt h ((mul_lt_mul_of_pos_right hsize (by positivity :
    (0 : ℤ) < 2 ^ (m + 164))).trans_eq ?_)
  rw [← pow_add, ← pow_add, show B + (m + 164) = m + (B + 164) by omega]

/-- Realization up to a signed carry for any number of rows, including zero. -/
theorem rows_carry {m D L B : ℕ} {z : ℤ} (hz : ¬ (3 : ℤ) ∣ z) (y : ℤ)
    (hD : m + 164 < D) (hL : L + 1 < 2 ^ B) :
    ∃ b : ℤ, SumShift L D z y b ∧ ∀ x x' : ℕ,
      x < 2 ^ m → x' < 2 ^ m → Hit m (3 * L) x x' →
        ∃ v c : ℤ, SumShift L D z y v ∧
          (x' : ℤ) - x - (v - b) = 2 ^ m * c ∧ |c| < 2 ^ (B + 164) := by
  obtain ⟨b, hb, hrow⟩ := encode_rows hz y hD L
  refine ⟨b, hb, ?_⟩
  intro x x' hx hx' hh
  obtain ⟨j, hj, w, hw, hs⟩ := hh
  obtain ⟨v, hv, hmod, hsize⟩ := hrow j hj w hw
  obtain ⟨c, hc⟩ := carry_dvd hs hmod
  exact ⟨v, c, hv, hc, carry_bound hL hx hx' hsize hc⟩

/-- One common empty row and one integer translation realize every move
of at most three marks. The carry is kept before any ternary reduction. -/
theorem single_row {m D : ℕ} {z : ℤ} (hz : ¬ (3 : ℤ) ∣ z) (y : ℤ)
    (hD : m + 164 < D) :
    ∃ t0 : ℤ, IsShift D z y t0 ∧ ∀ x x' : ℕ,
      x < 2 ^ m → x' < 2 ^ m → Hit m 3 x x' →
        ∃ t c : ℤ, IsShift D z y t ∧
          (x : ℤ) + t - t0 = (x' : ℤ) + 2 ^ m * c ∧ |c| < 2 ^ 170 := by
  obtain ⟨b, hb, h⟩ := rows_carry (L := 1) (B := 6) hz y hD (by decide)
  refine ⟨b, hb.one, ?_⟩
  intro x x' hx hx' hh
  obtain ⟨v, c, hv, hc, hsmall⟩ := h x x' hx hx' hh
  refine ⟨v, -c, hv.one, ?_, by rwa [abs_neg]⟩
  rw [mul_neg, ← hc]
  ring

end FourRoute
end
