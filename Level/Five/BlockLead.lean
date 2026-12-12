module

public import Level.Five.BlockDefs
import Level.FormA.VdC

/-!
# Filling the leading slot and switching a single power

The leading bit has 162 consecutive choices, one full period modulo
243. With one leading bit held fixed, the two low slots can then
change the integer translation by any prescribed available power of two.
-/

@[expose] public section
namespace FourRoute
open Finset
open scoped Pointwise
open Route (P)

private theorem leading_pow (k B : ℕ) (x : ℤ) (hx : ¬ (3 : ℤ) ∣ x) :
    ∃ e : ℕ, B < e ∧ e ≤ B + 2 * 3 ^ k ∧ (2 : ℤ) ^ e ≡ x [ZMOD (3 : ℤ) ^ (k + 1)] := by
  obtain ⟨u, hu⟩ : IsUnit (2 : ZMod (3 ^ (k + 1))) := by
    simpa using (ZMod.isUnit_iff_coprime 2 (3 ^ (k + 1))).2
      (Nat.Coprime.pow_right _ (by norm_num))
  obtain ⟨v, hv⟩ : IsUnit (x : ZMod (3 ^ (k + 1))) := by
    rw [ZMod.coe_int_isUnit_iff_isCoprime]
    push_cast
    exact (Int.prime_three.coprime_iff_not_dvd.mpr hx).pow_left
  have ho : orderOf u = 2 * 3 ^ k := by
    rw [← orderOf_units, hu, CollatzPosDens.Level.DesignP.orderOf_two]
  have htop : Subgroup.zpowers u = ⊤ := by
    rw [← Subgroup.card_eq_iff_eq_top, Nat.card_zpowers, ho, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient, Nat.totient_prime_pow_succ Nat.prime_three]
    exact Nat.mul_comm _ _
  -- Translate the residue before taking its representative in a single period.
  have hmem : (u ^ (B + 1))⁻¹ * v ∈ Subgroup.zpowers u := by
    rw [htop]
    exact Subgroup.mem_top _
  obtain ⟨j, hj, hpow⟩ := mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp hmem)
  rw [mem_range, ho] at hj
  have hprod : u ^ (B + 1 + j) = v := by
    rw [pow_add u (B + 1) j, hpow, mul_inv_cancel_left]
  refine ⟨B + 1 + j, by omega, by omega, ?_⟩
  have he : (((2 : ℤ) ^ (B + 1 + j) : ℤ) : ZMod (3 ^ (k + 1))) = x := by
    rw [Int.cast_pow, Int.cast_ofNat, ← hu, ← hv, ← Units.val_pow_eq_pow_val, hprod]
  have hmod := (ZMod.intCast_eq_intCast_iff ((2 : ℤ) ^ (B + 1 + j)) x (3 ^ (k + 1))).mp he
  push_cast at hmod
  exact hmod

theorem leading (B : ℕ) (x : ℤ) (hx : ¬ (3 : ℤ) ∣ x) :
    ∃ e : ℕ, B < e ∧ e ≤ B + 162 ∧ (2 : ℤ) ^ e ≡ x [ZMOD Q] :=
  leading_pow 4 B x hx

def row (e a b c : ℕ) : ℕ → ℕ
  | 0 => e
  | 1 => a
  | 2 => b
  | _ => c

theorem row_valid {D e a b c : ℕ} (he : e < D) (ha : a < e) (hb : b < a) (hc : c < b) :
    Valid D (row e a b c) := by
  refine ⟨he, fun j hj => ?_⟩
  interval_cases j
  · exact ha
  · exact hb
  · exact hc

theorem row_H (e a b c : ℕ) :
    H (row e a b c) = 2 ^ e + (3 * 2 ^ a + 9 * 2 ^ b + 27 * 2 ^ c) := rfl

theorem base_unit {D : ℕ} {z : ℤ} (hz : ¬ (3 : ℤ) ∣ z) (y : ℤ) :
    ¬ (3 : ℤ) ∣ base D z y := by
  have hy : (3 : ℤ) ∣ 81 * y := dvd_mul_of_dvd_left (by norm_num) _
  rw [base, dvd_sub_left hy]
  intro h
  have h2 := Int.prime_three.dvd_of_dvd_pow ((Int.prime_three.dvd_or_dvd h).resolve_right hz)
  norm_num at h2

/-- Any prescribed decreasing tail can be completed, starting just above B. -/
theorem complete_row {D B a b c : ℕ} {z : ℤ} (hz : ¬ (3 : ℤ) ∣ z) (y : ℤ)
    (ha : a ≤ B) (hb : b < a) (hc : c < b) (hD : B + 162 < D) :
    ∃ (e : ℕ) (v : ℤ), B < e ∧ e ≤ B + 162 ∧
      base D z y - H (row e a b c) = Q * v ∧ IsShift D z y v := by
  let u : ℤ := 3 * 2 ^ a + 9 * 2 ^ b + 27 * 2 ^ c
  have hu : (3 : ℤ) ∣ u := ⟨2 ^ a + 3 * 2 ^ b + 9 * 2 ^ c, by unfold u; ring⟩
  have hx : ¬ (3 : ℤ) ∣ base D z y - u := by
    rw [dvd_sub_left hu]
    exact base_unit hz y
  obtain ⟨e, he, he', hmod⟩ := leading B _ hx
  obtain ⟨v, hv⟩ := Int.modEq_iff_dvd.mp hmod
  have hv' : base D z y - H (row e a b c) = Q * v := by
    change base D z y - (2 ^ e + u) = Q * v
    rw [← hv]
    ring
  exact ⟨e, v, he, he', hv', row e a b c, row_valid (he'.trans_lt hD) (ha.trans_lt he) hb hc, hv'⟩

/-- An exact switch over the integers. The leading exponent stays fixed. -/
theorem switch {D t : ℕ} {z : ℤ} (hz : ¬ (3 : ℤ) ∣ z) (y : ℤ) (ht : t + 168 < D) :
    ∃ v : ℤ, IsShift D z y v ∧ IsShift D z y (v + 2 ^ t) := by
  obtain ⟨e, v, he, he', hv, hm⟩ := complete_row hz y
    (le_rfl : t + 6 ≤ t + 6) (by omega : t + 3 < t + 6)
    (by omega : t < t + 3) (by omega : t + 6 + 162 < D)
  refine ⟨v - 2 ^ t, ?_, by rwa [sub_add_cancel]⟩
  refine ⟨row e (t + 6) (t + 5) (t + 1),
    row_valid (by omega) he (by omega) (by omega), ?_⟩
  rw [mul_sub, ← hv, row_H, row_H]
  simp only [Q, pow_add]
  ring

theorem power_mem_sub {n D t : ℕ} {z : ℤ} (hz : ¬ (3 : ℤ) ∣ z) (y : ℤ)
    (ht : t + 168 < D) :
    (2 : ZMod (P n)) ^ t ∈ shifts n D z y - shifts n D z y := by
  obtain ⟨v, h0, h1⟩ := switch hz y ht
  refine Finset.mem_sub.mpr ⟨_, h1.mem n, _, h0.mem n, ?_⟩
  push_cast
  ring

end FourRoute
end
