module

public import Level.ShortRoute.Defs
import Level.FormA.VdC

/-! # Integral reconstruction and carry correction for a twenty-letter block -/

@[expose] public section
namespace ShortRoute

open Finset
open scoped Pointwise
open Route (P w width bits)
open CollatzPosDens.Level.DesignP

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
  leading_pow 20 B x hx

/-- Fill the leading position without altering the prescribed tail. -/
theorem lead_word {n : ℕ} {z : ℤ} (hz : ¬ (3 : ℤ) ∣ z) (y : ℤ) (b : ℕ → ℕ)
    (B : ℕ) (hb : b 1 ≤ B) (hp : 0 < b 18)
    (hm : ∀ j : ℕ, 1 ≤ j → j < 18 → b (j+1) < b j) (hB : B + period < 4*n) :
    ∃ e : ℕ, B < e ∧ e ≤ B + period ∧ ∃ v : ℤ,
      base n z y - (2^e + tail b) = Q*v ∧ (v : ZMod (P n)) ∈ shifts n z y := by
  have ht : (3 : ℤ) ∣ tail b := by
    unfold tail
    refine dvd_add (dvd_sum ?_) (dvd_pow_self _ (by decide))
    intro j _
    exact dvd_mul_of_dvd_left (dvd_pow_self _ (Nat.succ_ne_zero j)) _
  have hx : ¬ (3 : ℤ) ∣ base n z y - tail b := by
    rw [dvd_sub_left ht, base, dvd_sub_left (dvd_mul_of_dvd_left
      (dvd_pow_self (3 : ℤ) (show 20 ≠ 0 by decide)) y)]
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

/-- After removing the first inverse letter, all later terms have a factor of three. -/
private def blockOffset (s : ℕ) (u : ℕ → ℕ) : ℤ :=
  ∑ j ∈ range s, (3 : ℤ) ^ j * 2 ^ u (j + 1)

private theorem blockOffset_step (s : ℕ) (u : ℕ → ℕ) :
    blockOffset (s + 1) u =
      2 ^ u 1 + 3 * blockOffset s (fun j => u (j + 1)) := by
  unfold blockOffset
  rw [sum_range_succ', pow_zero, one_mul, add_comm, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [pow_succ', mul_assoc]

/-- The consecutive differences of the remaining lengths are the exact valuations. -/
private theorem blockAux (s : ℕ) (u : ℕ → ℕ) {a : ℕ} {v : ℤ}
    (ha : Odd a) (hend : u s = 0) (hdec : ∀ j < s, u (j + 1) < u j)
    (he : (2 : ℤ) ^ u 0 * a - blockOffset s u = 3 ^ s * v) :
    ∃ t : ℕ, (t : ℤ) = v ∧ Odd t ∧ collatzAccel^[s] t = a ∧
      2 ^ u 0 * a ≤ 4 ^ s * t ∧ t ≤ 2 ^ u 0 * a := by
  induction s generalizing u a with
  | zero =>
      refine ⟨a, ?_, ha, rfl, ?_, ?_⟩
      · simpa [blockOffset, hend] using he
      · simp [hend]
      · simp [hend]
  | succ s ih =>
      let d := u 0 - u 1
      have hlt : u 1 < u 0 := hdec 0 (Nat.succ_pos _)
      have hd : 1 ≤ d := Nat.sub_pos_of_lt hlt
      have hsum : u 1 + d = u 0 := Nat.add_sub_cancel' hlt.le
      have hf : (2 : ℤ) ^ u 1 * (2 ^ d * a - 1) =
          3 * (3 ^ s * v + blockOffset s (fun j => u (j + 1))) := by
        rw [mul_sub, mul_one, ← mul_assoc, ← pow_add, hsum]
        rw [blockOffset_step, pow_succ' (3 : ℤ) s] at he
        linear_combination he
      have h3 : (3 : ℤ) ∣ 2 ^ d * a - 1 := by
        have hprod : (3 : ℤ) ∣ 2 ^ u 1 * (2 ^ d * a - 1) := ⟨_, hf⟩
        exact (Int.prime_three.dvd_or_dvd hprod).resolve_left (three_not_dvd_two_pow _)
      obtain ⟨y, hy, hyo⟩ := pred_of_dvd hd ha h3
      have hz : (2 : ℤ) ^ d * a - 1 = 3 * y := by
        have h := congrArg (Nat.cast : ℕ → ℤ) hy
        push_cast at h
        linarith only [h]
      rw [hz, mul_left_comm] at hf
      have hrec : (2 : ℤ) ^ u 1 * y - blockOffset s (fun j => u (j + 1)) =
          3 ^ s * v :=
        sub_eq_of_eq_add (mul_left_cancel₀ (by norm_num : (3 : ℤ) ≠ 0) hf)
      obtain ⟨t, ht, hto, hit, hlo, hhi⟩ :=
        ih (fun j => u (j + 1)) hyo hend (fun j hj => hdec (j + 1) (Nat.succ_lt_succ hj)) hrec
      have heq : 2 ^ u 0 * a = 2 ^ u 1 * (3 * y + 1) := by
        rw [hy, ← mul_assoc, ← pow_add, hsum]
      refine ⟨t, ht, hto, ?_, ?_, ?_⟩
      · rw [Function.iterate_succ_apply', hit]
        exact collatzAccel_of_eq ha hy
      · have hypos := hyo.pos
        calc
          2 ^ u 0 * a = 2 ^ u 1 * (3 * y + 1) := heq
          _ ≤ 2 ^ u 1 * (4 * y) := Nat.mul_le_mul_left _ (by omega)
          _ = 4 * (2 ^ u 1 * y) := by ring
          _ ≤ 4 * (4 ^ s * t) := Nat.mul_le_mul_left 4 hlo
          _ = 4 ^ (s + 1) * t := by rw [pow_succ', mul_assoc]
      · rw [heq]
        exact hhi.trans (Nat.mul_le_mul_left (2 ^ u 1) (by omega : y ≤ 3 * y + 1))

/-- A valid block with integral quotient gives a positive odd source at depth 20. -/
theorem block {n a : ℕ} (ha : Odd a) {b : ℕ → ℕ} (hb : Valid n b) {v : ℤ}
    (he : (2 : ℤ) ^ (4 * n) * a - H b = 3 ^ 20 * v) :
    ∃ t : ℕ, (t : ℤ) = v ∧ Odd t ∧ collatzAccel^[20] t = a ∧
      2^(4*n)*a ≤ 4^20*t ∧ t ≤ 2^(4*n)*a := by
  let u : ℕ → ℕ
    | 0 => 4 * n
    | j + 1 => if j < 19 then b j else 0
  have hmid (j : ℕ) (hj : j < 19) : u (j + 1) = b j := by simp [u, hj]
  have hend : u 20 = 0 := by simp [u]
  have hdec : ∀ j < 20, u (j + 1) < u j := by
    rintro (_ | j) hj
    · rw [hmid 0 (by decide)]
      exact hb.1
    · rw [hmid j (by omega)]
      by_cases h : j < 18
      · rw [hmid (j + 1) (by omega)]
        exact hb.2.2 j h
      · have : j = 18 := by omega
        subst j
        rw [hend]
        exact hb.2.1
  have hoff : blockOffset 20 u = H b := by
    have hterms : (∑ j ∈ range 19, (3 : ℤ) ^ j * 2 ^ u (j + 1)) =
        ∑ j ∈ range 19, (3 : ℤ) ^ j * 2 ^ b j := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [hmid j (mem_range.mp hj)]
    calc
      blockOffset 20 u = (∑ j ∈ range (18+1), (3 : ℤ) ^ j * 2 ^ b j) + 3^19 := by
        unfold blockOffset
        rw [sum_range_succ _ 19, hterms, hend, pow_zero, mul_one]
      _ = H b := by
        rw [sum_range_succ']
        simp only [H, tail, pow_zero, one_mul]
        rw [add_comm _ ((2 : ℤ) ^ b 0), add_assoc]
  apply blockAux 20 u ha hend hdec
  rw [hoff]
  exact he

private theorem lift_block {n : ℕ} (hn : 1 ≤ n) {z y : ℤ} {u : ℕ}
    (x t : ZMod (P n)) (ht : t ∈ shifts n z y)
    (hu : (u : ℤ) ≡ z + Q * (x.val : ℤ) [ZMOD (3 : ℤ) ^ (n + 20)]) :
    ∃ (b : ℕ → ℕ) (v' : ℤ), Valid n b ∧
      (2 : ℤ) ^ (4 * n) * u - H b = 3 ^ 20 * v' ∧
      v' ≡ y + 3 * (((2 : ZMod (P n)) ^ (4 * n) * x + t).val : ℤ) [ZMOD (3 : ℤ) ^ n] := by
  obtain ⟨b, v, hb, he, hv⟩ := mem_shifts.mp ht
  obtain ⟨c, hc⟩ := Int.modEq_iff_add_fac.mp hu.symm
  let r := ((2 : ZMod (P n)) ^ (4 * n) * x + t).val
  have hr : ((r : ℤ) : ZMod (P n)) =
      (((2 : ℤ) ^ (4 * n) * x.val + v : ℤ) : ZMod (P n)) := by
    unfold r
    rw [Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_add, Int.cast_mul,
      Int.cast_pow, Int.cast_ofNat, Int.cast_natCast, ZMod.natCast_zmod_val, hv]
  obtain ⟨d, hd⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ (P n)).mp hr
  have hsum : (2 : ℤ) ^ (4 * n) * x.val + v = r + (P n : ℤ) * d := by
    rw [← hd]
    ring
  have hp : (3 : ℤ) ^ n = 3 * (P n : ℤ) := by
    unfold P
    push_cast
    rw [← pow_succ', Nat.sub_add_cancel hn]
  let k := d + (2 : ℤ) ^ (4 * n) * c
  refine ⟨b, y + 3 * (r : ℤ) + 3 ^ n * k, hb, ?_, ?_⟩
  · calc
      (2 : ℤ) ^ (4 * n) * u - H b =
          base n z y - H b + 3 ^ 20 * (y + 3 * (2 ^ (4 * n) * (x.val : ℤ) + v)
          + 3 ^ n * (2 ^ (4 * n) * c)) - Q * v := by
            rw [hc, pow_add (3 : ℤ) n 20]
            unfold base Q
            ring
      _ = _ := by
        rw [he, hsum, hp]
        unfold k
        ring
  · exact (Int.modEq_iff_add_fac.mpr ⟨k, rfl⟩).symm

private theorem block_growth {n u t k : ℕ} (hn : 40 + k ≤ 4 * n)
    (h : 2 ^ (4 * n) * u ≤ 4 ^ 20 * t) : 2 ^ k * u ≤ t := by
  have h' : 2 ^ (40 + k) * u ≤ 4 ^ 20 * t :=
    (Nat.mul_le_mul_right u (Nat.pow_le_pow_right (by decide) hn)).trans h
  rw [pow_add, mul_assoc, show (2 : ℕ) ^ 40 = 4 ^ 20 by norm_num] at h'
  exact Nat.le_of_mul_le_mul_left h' (by positivity)

theorem route_step {q i : ℕ} (hq : 2 ^ 57 ≤ q) (a : ℤ)
    (hblock : ∀ {n u : ℕ}, Odd u → ∀ {b : ℕ → ℕ}, Valid n b → ∀ {v : ℤ},
      (2 : ℤ) ^ (4 * n) * u - H b = 3 ^ 20 * v →
      ∃ t : ℕ, (t : ℤ) = v ∧ Odd t ∧ collatzAccel^[20] t = u ∧
        2 ^ (4 * n) * u ≤ 4 ^ 20 * t ∧ t ≤ 2 ^ (4 * n) * u) :
    Link (q + 20 * i) (Routes q a i) (Routes q a (i + 1)) := by
  intro z y _ _ x s hs prev u ho hu
  let n := q + 20 * i
  have hn : 2 ^ 57 ≤ n := hq.trans (Nat.le_add_right _ _)
  have hstep : q + 20 * (i + 1) = n + 20 := by unfold n; omega
  rw [hstep] at hu
  obtain ⟨b, v, hb, he, hv⟩ := lift_block (n := n) (by omega) x s hs hu
  obtain ⟨t, ht, hodd, hT, hlo, hhi⟩ := hblock ho hb he
  rw [← ht] at hv
  obtain ⟨w, hw, hW, hres, hlow, hhigh⟩ := prev t hodd hv
  refine ⟨w, hw, ?_, hres, ?_, ?_⟩
  · rw [show 20 * (i + 1) = 20 + 20 * i by omega, Function.iterate_add_apply, hW, hT]
  · have htg : 2 ^ 100000 * u ≤ t := block_growth (n := n) (k := 100000) (by omega) hlo
    rw [Nat.mul_succ, pow_add, mul_assoc]
    exact (Nat.mul_le_mul_left _ htg).trans hlow
  · calc
      w ≤ 2 ^ (4 * i * n) * t := hhigh
      _ ≤ 2 ^ (4 * i * n) * (2 ^ (4 * n) * u) := Nat.mul_le_mul_left _ hhi
      _ = 2 ^ (4 * (i + 1) * n) * u := by
        rw [← mul_assoc, ← pow_add, show 4 * i * n + 4 * n = 4 * (i + 1) * n by ring]
      _ ≤ 2 ^ (4 * (i + 1) * (q + 20 * (i + 1))) * u := by
        rw [hstep]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
          (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)))

/-- The exponents in positions 1 through 16 are shared by both words. -/
private def correctionSlots (t e u v j : ℕ) : ℕ :=
  if j = 0 then e else if j ≤ 16 then t + 70 - j else if j = 17 then t + u else t + v

private theorem correctionValid {n t e u v : ℕ}
    (he : t + 70 < e) (hn : e < 4 * n) (hu : u ≤ 7) (hv : 0 < v) (hvu : v < u) :
    Valid n (correctionSlots t e u v) := by
  refine ⟨hn, ?_, ?_⟩
  · change 0 < t + v
    omega
  · intro j hj
    by_cases hz : j = 0
    · subst j
      change t + 70 - 1 < e
      omega
    by_cases hl : j < 16
    · have h₁ : j + 1 ≤ 16 := hl
      have h₂ : j ≤ 16 := hl.le
      simp only [correctionSlots, ite_eq_right (Nat.succ_ne_zero j), ite_eq_right hz,
        ite_eq_left h₁, ite_eq_left h₂]
      omega
    have hlast : j = 16 ∨ j = 17 := by omega
    rcases hlast with rfl | rfl
    · change t + u < t + 70 - 16
      omega
    · change t + v < t + u
      omega

private def correctionPrefix (t : ℕ) : ℤ :=
  ∑ j ∈ range 16, (3 : ℤ) ^ (j+1) * 2 ^ (t + 70 - (j+1))

private theorem correctionTail (t e u v : ℕ) :
    tail (correctionSlots t e u v) =
      correctionPrefix t + 3 ^ 17 * 2 ^ (t+u) + 3 ^ 18 * 2 ^ (t+v) + 3 ^ 19 := by
  have h : (∑ j ∈ range 16, (3 : ℤ) ^ (j+1) * 2 ^ correctionSlots t e u v (j+1)) =
      correctionPrefix t := by
    unfold correctionPrefix
    refine sum_congr rfl fun j hj => ?_
    have hj' : j + 1 ≤ 16 := mem_range.mp hj
    simp only [correctionSlots, Nat.succ_ne_zero, ite_false, hj', ite_true]
  unfold tail
  rw [sum_range_succ, sum_range_succ, h]
  rfl

private theorem correctionUnit {n : ℕ} {z : ℤ} (hz : ¬ (3 : ℤ) ∣ z)
    (y : ℤ) (b : ℕ → ℕ) : ¬ (3 : ℤ) ∣ base n z y - tail b := by
  have hd : (3 : ℤ) ∣ tail b := by
    unfold tail
    refine dvd_add (dvd_sum fun j _ => ?_) (dvd_pow_self 3 (by decide))
    exact (dvd_pow_self (3 : ℤ) (Nat.succ_ne_zero j)).mul_right _
  have hy : (3 : ℤ) ∣ 3 ^ 20 * y := (dvd_pow_self 3 (by decide)).mul_right _
  rw [dvd_sub_left hd, base, dvd_sub_left hy]
  intro h
  have h2 := Int.prime_three.dvd_of_dvd_pow ((Int.prime_three.dvd_or_dvd h).resolve_right hz)
  norm_num at h2

/-- Changing only the last two slots gives the desired power of two.
The common leading exponent enforces the prescribed output fiber. -/
theorem correct {n : ℕ} (hs : Window n) {z : ℤ} (hz : ¬ (3 : ℤ) ∣ z) (y : ℤ)
    (hl : ∀ (B : ℕ) (x : ℤ), ¬ (3 : ℤ) ∣ x →
      ∃ e : ℕ, B < e ∧ e ≤ B + period ∧ (2 : ℤ) ^ e ≡ x [ZMOD Q])
    (t : ℕ) (ht : t ≤ bits n + extra) :
    (2 : ZMod (P n)) ^ (t + 1) ∈ shifts n z y - shifts n z y := by
  obtain ⟨e, he, he', hc⟩ := hl (t + 70) (base n z y - tail (correctionSlots t 0 3 1))
    (correctionUnit hz y _)
  have hn : e < 4 * n := by
    have hsize := hs.1
    clear hs
    unfold bits width w extra at ht
    unfold period at he'
    omega
  obtain ⟨v, hv⟩ := Int.modEq_iff_dvd.mp hc
  have h₁ : base n z y - H (correctionSlots t e 3 1) = Q * v := by
    rw [← hv, H, correctionTail, correctionTail]
    change base n z y - (2 ^ e + _) = _
    ring
  have h₂ : base n z y - H (correctionSlots t e 7 4) = Q * (v - 2 ^ (t+1)) := by
    rw [mul_sub, ← h₁, H, H, correctionTail, correctionTail]
    change base n z y - (2 ^ e + _) = base n z y - (2 ^ e + _) - _
    simp only [Q, pow_add]
    ring
  refine Finset.mem_sub.mpr ⟨(v : ZMod (P n)), mem_shifts.mpr
    ⟨correctionSlots t e 3 1, v, correctionValid he hn (by decide) (by decide) (by decide),
      h₁, rfl⟩, ((v - 2 ^ (t+1) : ℤ) : ZMod (P n)), mem_shifts.mpr
    ⟨correctionSlots t e 7 4, v - 2 ^ (t+1),
      correctionValid he hn (by decide) (by decide) (by decide), h₂, rfl⟩, ?_⟩
  push_cast
  ring

end ShortRoute
