module

public import Level.Route.Defs
import Level.FormA.VdC

/-! # Choosing the first exponent in a routing word -/

@[expose] public section

open Finset

namespace Route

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

/-- Any full period strictly after `B` contains an exponent giving the requested unit. -/
theorem leading (B : ℕ) (x : ℤ) (hx : ¬ (3 : ℤ) ∣ x) :
    ∃ e : ℕ, B < e ∧ e ≤ B + period ∧ (2 : ℤ) ^ e ≡ x [ZMOD Q] :=
  leading_pow 62 B x hx

/-- Fill the leading position without altering the prescribed tail. -/
theorem lead_word {n : ℕ} {z : ℤ} (hz : ¬ (3 : ℤ) ∣ z) (y : ℤ) (b : ℕ → ℕ)
    (B : ℕ) (hb : b 1 ≤ B) (hp : 0 < b 60)
    (hm : ∀ j : ℕ, 1 ≤ j → j < 60 → b (j+1) < b j) (hB : B + period < 4*n) :
    ∃ e : ℕ, B < e ∧ e ≤ B + period ∧ ∃ v : ℤ,
      base n z y - (2^e + tail b) = Q*v ∧ (v : ZMod (P n)) ∈ shifts n z y := by
  have ht : (3 : ℤ) ∣ tail b := by
    unfold tail
    refine dvd_add (dvd_sum ?_) (dvd_pow_self _ (by decide))
    intro j _
    exact dvd_mul_of_dvd_left (dvd_pow_self _ (Nat.succ_ne_zero j)) _
  have hx : ¬ (3 : ℤ) ∣ base n z y - tail b := by
    rw [dvd_sub_left ht, base, dvd_sub_left (dvd_mul_of_dvd_left
      (dvd_pow_self (3 : ℤ) (show 62 ≠ 0 by decide)) y)]
    intro h
    have htwo := (Int.prime_three.dvd_or_dvd h).resolve_right hz
    have := Int.prime_three.dvd_of_dvd_pow htwo
    norm_num at this
  obtain ⟨e, he, he', hmod⟩ := leading B _ hx
  obtain ⟨v, hv⟩ := Int.modEq_iff_dvd.mp hmod
  have heq : base n z y - (2^e + tail b) = Q*v := by
    rw [← hv]
    omega
  let c : ℕ → ℕ
    | 0 => e
    | j + 1 => b (j + 1)
  have hc : Valid n c := by
    refine ⟨he'.trans_lt hB, hp, ?_⟩
    intro j hj
    cases j with
    | zero => exact hb.trans_lt he
    | succ j => exact hm (j + 1) (Nat.succ_pos j) hj
  exact ⟨e, he, he', v, heq, mem_shifts.mpr ⟨c, v, hc, heq, rfl⟩⟩

end Route
