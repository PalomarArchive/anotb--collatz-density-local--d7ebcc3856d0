module

public import Level.Dyadic.Energy

/-!
# Parseval on one odd frequency class

The shift by half the modulus gives the difference between even and odd
energies. This difference counts pairs of words and is nonnegative. Negation
then splits the odd energy equally between the two cosets of the powers of 3.
-/

@[expose] public section
namespace CollatzLocal.Binary
open Finset ComplexConjugate

/-- The Fourier transform of the energy is a nonnegative pair count. -/
theorem energy_twist_nonneg (h j : ℕ) (k : ZMod (2 ^ h)) :
    0 ≤ ∑ x : ZMod (2 ^ h), ‖band h j x‖ ^ 2 * (ZMod.stdAddChar (x * k)).re := by
  have he : (∑ x : ZMod (2 ^ h), ‖band h j x‖ ^ 2 * (ZMod.stdAddChar (x * k)).re) =
      (∑ x : ZMod (2 ^ h), ((‖band h j x‖ ^ 2 : ℝ) : ℂ) * ZMod.stdAddChar (x * k)).re := by
    rw [Complex.re_sum]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      MulZeroClass.zero_mul, sub_zero]
  have hp (x a b : ZMod (2 ^ h)) :
      ZMod.stdAddChar (x * a) * conj (ZMod.stdAddChar (x * b)) * ZMod.stdAddChar (x * k) =
        ZMod.stdAddChar (x * (a - b + k)) := by
    rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul,
      _root_.mul_add, mul_sub, sub_eq_add_neg]
  rw [he]
  simp_rw [Complex.ofReal_pow, ← Complex.mul_conj', band, map_sum, sum_mul_sum, sum_mul, hp]
  rw [sum_comm, Complex.re_sum]
  refine sum_nonneg fun w _ => ?_
  rw [sum_comm, Complex.re_sum]
  refine sum_nonneg fun v _ => ?_
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar _), Complex.natCast_re]
  positivity

theorem band_neg (h j : ℕ) (x : ZMod (2 ^ h)) :
    band h j (-x) = conj (band h j x) := by
  simp only [band, _root_.neg_mul, AddChar.map_neg_eq_conj, map_sum]

private theorem odd_char {h : ℕ} (hh : 0 < h) (x : ZMod (2 ^ h)) (hx : Odd x.val) :
    ZMod.stdAddChar (x * (↑(2 ^ (h - 1) : ℕ) : ZMod (2 ^ h))) = -1 := by
  let k : ZMod (2 ^ h) := ↑(2 ^ (h - 1) : ℕ)
  have he : (2 : ℕ) * 2 ^ (h - 1) = 2 ^ h := by
    rw [← pow_succ', Nat.sub_add_cancel hh]
  have hk : 2 * k = 0 := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat, k] using
      (congrArg (fun n : ℕ => (n : ZMod (2 ^ h))) he).trans (ZMod.natCast_self _)
  have hn : k ≠ 0 := by
    intro hk0
    have hd := (ZMod.natCast_eq_zero_iff (2 ^ (h - 1)) (2 ^ h)).mp hk0
    exact Nat.not_dvd_of_pos_of_lt (by positivity)
      (Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)) hd
  have hxk : x * k = k := by
    obtain ⟨b, hb⟩ := hx
    rw [← ZMod.natCast_zmod_val x, hb, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    calc (2 * (b : ZMod (2 ^ h)) + 1) * k = ↑b * (2 * k) + k := by ring
      _ = k := by rw [hk, MulZeroClass.mul_zero, _root_.zero_add]
  change ZMod.stdAddChar (x * k) = -1
  rw [hxk]
  have hs : ZMod.stdAddChar k ^ 2 = 1 := by
    rw [sq, ← AddChar.map_add_eq_mul, ← two_mul, hk, AddChar.map_zero_eq_one]
  refine (sq_eq_one_iff.mp hs).resolve_left fun h1 => hn ?_
  exact ZMod.injective_stdAddChar (h1.trans (AddChar.map_zero_eq_one _).symm)

/-- At most a quarter of each band's energy can lie on a set of odd
frequencies that contains no pair of negatives. -/
theorem energy_part_quarter {h : ℕ} (hh : 0 < h) (j : ℕ) (S : Finset (ZMod (2 ^ h)))
    (ho : ∀ x ∈ S, Odd x.val) (hd : ∀ x ∈ S, -x ∉ S) :
    ∑ x ∈ S, ‖band h j x‖^2 ≤ (∑ x : ZMod (2^h), ‖band h j x‖^2) / 4 := by
  let k : ZMod (2 ^ h) := ↑(2 ^ (h - 1) : ℕ)
  let F (x : ZMod (2 ^ h)) := ‖band h j x‖^2 * (1 - (ZMod.stdAddChar (x * k)).re)
  have hF (x : ZMod (2 ^ h)) : 0 ≤ F x := by
    apply mul_nonneg (sq_nonneg _)
    apply sub_nonneg.mpr
    exact (Complex.re_le_norm _).trans_eq (AddChar.norm_apply _ _)
  have hneg (x : ZMod (2 ^ h)) : F (-x) = F x := by
    simp only [F, band_neg, Complex.norm_conj, _root_.neg_mul,
      AddChar.map_neg_eq_conj, Complex.conj_re]
  have hodd : ∑ x ∈ S, F x = (∑ x ∈ S, ‖band h j x‖^2) * 2 := by
    rw [sum_mul]
    refine sum_congr rfl fun x hx => ?_
    have ht : ZMod.stdAddChar (x * k) = -1 := odd_char hh x (ho x hx)
    simp only [F, ht, Complex.neg_re, Complex.one_re]
    ring
  have hdis : Disjoint S (S.image (fun x => -x)) := by
    refine disjoint_left.mpr fun x hx h => ?_
    obtain ⟨y, hy, rfl⟩ := mem_image.mp h
    exact hd y hy hx
  have hs := sum_le_sum_of_subset_of_nonneg (f := F)
    (subset_univ (S ∪ S.image (fun x => -x))) (fun x _ _ => hF x)
  rw [sum_union hdis, sum_image (fun x _ y _ he => neg_injective he)] at hs
  simp_rw [hneg, hodd] at hs
  have htotal : ∑ x, F x ≤ ∑ x : ZMod (2 ^ h), ‖band h j x‖ ^ 2 := by
    simp only [F, mul_sub, _root_.mul_one, sum_sub_distrib]
    exact sub_le_self _ (energy_twist_nonneg h j k)
  linarith

theorem energy_quarter {h : ℕ} (hh : 0 < h) (S : Finset (ZMod (2 ^ h)))
    (ho : ∀ x ∈ S, Odd x.val) (hd : ∀ x ∈ S, -x ∉ S) :
    ∑ x ∈ S, ∑ j ∈ range (h+1), ‖band h j x‖^2 ≤ (2:ℝ)^h * 2^h / 4 := by
  rw [← energy, sum_comm]
  calc _ ≤ ∑ j ∈ range (h+1), (∑ x : ZMod (2^h), ‖band h j x‖^2) / 4 :=
          sum_le_sum fun j _ => energy_part_quarter hh j S ho hd
    _ = _ := by rw [← sum_div, sum_comm]

end CollatzLocal.Binary
end
