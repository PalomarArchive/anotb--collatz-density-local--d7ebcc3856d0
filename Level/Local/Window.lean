module

public import Level.Local.Clock

/-!
# Localized count at the new precision

Adapted from Level.Advance.Window. The numerical hypotheses and the
mixing estimate are supplied by the reduced schedule.
-/

@[expose] public section
open Finset
namespace CollatzPosDens.Level.FixedTime.Sched
variable {σ : Sched}

theorem src_mem_bandSet7 (hσ : σ.Engine7) {t r k c : ℕ}
    (hlarge : 2 ^ 127 ≤ c) (hodd : Odd t) (ht : 2 ^ 10 ≤ t)
    (hr : collatzAccel^[r] t = 1) (hk : collatz^[k] t = 1) (hkr : 2 ^ k ≤ 8 ^ r * t)
    (hc : (3 * r + 2 : ℝ) ≤ c / 100000000) {J : ℕ} (hJ : 1 ≤ J) {X : ℝ}
    (hX : σ.Reachable J X t) (hXc : (2 : ℝ) ^ c * t ≤ X * (1 - 2 / t))
    {p : BWord × BWord} (hp : p ∈ σ.termPairs J X t) :
    ((pairSrc p t).num).toNat ∈ BandSet (4 * X) := by
  have ht1 : 1 ≤ t := le_trans Nat.one_le_two_pow ht
  obtain ⟨s, hs1, hs⟩ := exists_pairSrc_eq ht1 hp
  have hnum : (pairSrc p t).num = (s : ℤ) := by rw [hs]; exact Rat.num_natCast s
  have hsn : ((pairSrc p t).num).toNat = s := by rw [hnum]; simp
  rw [hsn]
  obtain ⟨hwin1, hwin2⟩ := pair_window7 hσ ht hJ hX hp
  obtain ⟨hval, hlast, hθ0, hθ1, Δ, hΔ, hΔs⟩ := pair_clockData7 hσ ht hJ hX hp
    ((mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hlarge)
      (Nat.cast_nonneg t)).trans (hXc.trans hwin1))
  rw [hnum] at hwin1 hwin2 hΔs
  push_cast at hwin1 hwin2 hΔs
  set u := p.1 ++ p.2 with hu
  have hsrc : bsrc u t = s := hs
  -- the exact identity
  have hid : (s : ℝ) * 3 ^ ones u = (t - boff u) * 2 ^ u.length := by
    have haff := affine_identity u (t : ℚ)
    rw [hsrc] at haff
    have h := congrArg (fun x : ℚ => (x : ℝ)) haff
    push_cast at h
    have hb : (bwt u : ℝ) = 3 ^ ones u / 2 ^ u.length := by simp only [bwt]; push_cast; ring
    rw [hb] at h
    field_simp at h
    linarith
  have hst : (2 : ℝ) ^ c * t ≤ s := hXc.trans hwin1
  obtain ⟨hD, hLD⟩ := clock_localized ht hθ0 hθ1 hid hΔ hΔs hst hkr hc
  have hband : 4 * X < ((5 * s : ℕ) : ℝ) := by
    push_cast
    have ht0 : (0 : ℝ) < t := by exact_mod_cast ht1
    have ht2 : (2 : ℝ) ^ 10 ≤ t := by exact_mod_cast ht
    have h2t : 2 / (t : ℝ) ≤ 1 / 8 := by rw [div_le_iff₀ ht0]; linarith
    have hX0 : 0 < X := hX.1
    nlinarith [mul_le_mul_of_nonneg_left h2t hX0.le]
  refine ⟨hwin2, hband, odd_of_bsrc ht1 hlast hsrc, ⟨u.length + ones u + k, ?_, ?_⟩,
    ⟨ones u + r, ?_, ?_⟩⟩
  · exact Nat.le_floor (by push_cast at hLD ⊢; linarith)
  · rw [add_comm, Function.iterate_add_apply, collatz_iterate_of_bsrc ht1 hsrc, hk]
  · exact Nat.le_floor (by push_cast at hD ⊢; linarith)
  · rw [add_comm, Function.iterate_add_apply, collatzAccel_iterate_of_bsrc hodd hlast hsrc, hr]

theorem band_count_of_seed7 (hσ : σ.Engine7) {t r k c : ℕ}
    (hlarge : 2 ^ 127 ≤ c) (hodd : Odd t) (ht : 2 ^ 10 ≤ t)
    (hper : ¬ TPeriodic t) (hZ : (8763 / 10000 : ℝ) ≤ σ.Z 0 t) (hr : collatzAccel^[r] t = 1)
    (hk : collatz^[k] t = 1) (hkr : 2 ^ k ≤ 8 ^ r * t) (hc1 : σ.aR 1 ≤ c + 1)
    (hc2 : (3 * r + 2 : ℝ) ≤ c / 100000000) {Y : ℝ} (hY : (2 : ℝ) ^ (c + 3) * t ≤ Y) :
    2 ^ (-200 : ℤ) * (t : ℝ) ^ (-(25 / 11 : ℝ)) * Y ≤ ((BandSet Y).ncard : ℝ) := by
  classical
  have ht1 : 1 ≤ t := le_trans Nat.one_le_two_pow ht
  have ht0 : (0 : ℝ) < t := by exact_mod_cast ht1
  have ht2 : (2 : ℝ) ^ 10 ≤ t := by exact_mod_cast ht
  set X := Y / 4 with hXdef
  have hXc1 : (t : ℝ) * 2 ^ (c + 1) ≤ X := by
    have e : (2 : ℝ) ^ (c + 3) = 2 ^ (c + 1) * 4 := by ring
    rw [e] at hY
    rw [hXdef, le_div_iff₀ (by norm_num)]
    linarith
  have hX0 : 0 ≤ X := le_trans (by positivity) hXc1
  have h2a : (2 : ℝ) ^ σ.aR 1 ≤ 2 ^ (c + 1) := by
    have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hc1
    rwa [show ((c : ℝ) + 1) = ((c + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast] at this
  obtain ⟨J, hJ, hX⟩ := exists_reachable7 hσ ht1
    ((mul_le_mul_of_nonneg_left h2a ht0.le).trans hXc1)
  -- the window `X(1 - 2/t) ≥ X/2`
  have hhalf : X / 2 ≤ X * (1 - 2 / t) := by
    have h2t : 2 / (t : ℝ) ≤ 1 / 2 := by rw [div_le_iff₀ ht0]; linarith
    have := mul_le_mul_of_nonneg_left h2t hX0
    have e : X * (1 - 2 / t) = X - X * (2 / t) := by ring
    rw [e]
    linarith
  have hXc : (2 : ℝ) ^ c * t ≤ X * (1 - 2 / t) := by
    rw [pow_succ] at hXc1
    linarith
  -- (F3) + (T1) + budget: `Z^term ≥ 2^{-10}`
  have hZJ := Z_ge7 hσ ht J
  have hT := abs_Zterm_sub_Z_le7 hσ ht hJ hX
  have hB := hσ.budget J hJ
  have hZt : (2 : ℝ) ^ (-10 : ℤ) ≤ σ.Zterm J X t := by
    have := neg_abs_le (σ.Zterm J X t - σ.Z J t)
    generalize (2 : ℝ) ^ (-10 : ℤ) = c0 at hB ⊢
    linarith
  -- (T2) census
  have hcen := Zterm_le_census7 hσ ht hper hJ hX
  rw [show (2 : ℝ) ^ (-10 : ℤ) = 1 / 1024 by norm_num] at hZt
  rw [show (2 : ℝ) ^ (-32 : ℤ) = 1 / 2 ^ 32 by norm_num] at hcen
  set P := (t : ℝ) ^ (14 / 11 : ℝ) with hPdef
  have hP : 0 < P := Real.rpow_pos_of_pos ht0 _
  set β := σ.betaTerm J X t with hβdef
  have hβP : 1 / 2 ^ 188 ≤ β * P := by
    have : (1 : ℝ) / 2048 ≤ 2 ^ 177 * (β * P) := by
      have e : (2 : ℝ) ^ 177 * P * β = 2 ^ 177 * (β * P) := by ring
      rw [← e]
      norm_num at hZt hcen ⊢
      linarith
    have e : (2 : ℝ) ^ 188 = 2048 * 2 ^ 177 := by norm_num
    rw [e, div_le_iff₀ (by positivity)]
    linarith
  have hcard := card_src_ge7 hσ ht hper hJ hX
  have ht25 : (t : ℝ) ^ (-(25 / 11 : ℝ)) = (P * t)⁻¹ := by
    rw [Real.rpow_neg ht0.le, show (25 / 11 : ℝ) = 14 / 11 + 1 by norm_num,
      Real.rpow_add ht0, Real.rpow_one]
  have hK : 0 ≤ Y * (P * t)⁻¹ := by
    have : 0 ≤ Y := by rw [hXdef] at hX0; linarith
    positivity
  have hβt : β / t = (β * P) * (P * t)⁻¹ := by field_simp
  -- the sources lie in the clock set
  set F := (σ.termPairs J X t).image fun p => (pairSrc p t).num with hF
  have hsub : ∀ z ∈ F, z.toNat ∈ BandSet Y ∧ 1 ≤ z := by
    intro z hz
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hz
    refine ⟨?_, ?_⟩
    · have := src_mem_bandSet7 hσ hlarge hodd ht hr hk hkr hc2 hJ hX hXc hp
      rwa [show 4 * X = Y by rw [hXdef]; ring] at this
    · obtain ⟨s, hs1, hs⟩ := exists_pairSrc_eq ht1 hp
      rw [hs, Rat.num_natCast]
      exact_mod_cast hs1
  have hinj : Set.InjOn Int.toNat (F : Set ℤ) := fun a ha b hb h => by
    have := (hsub a ha).2
    have := (hsub b hb).2
    omega
  have hfin : (BandSet Y).Finite :=
    (Set.finite_lt_nat ⌈Y⌉₊).subset fun n hn => Nat.lt_ceil.2 hn.1
  have hnat : F.card ≤ (BandSet Y).ncard := by
    rw [← card_image_of_injOn hinj, ← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard (fun n hn => ?_) hfin
    obtain ⟨z, hz, rfl⟩ := mem_image.1 (mem_coe.1 hn)
    exact (hsub z hz).1
  calc 2 ^ (-200 : ℤ) * (t : ℝ) ^ (-(25 / 11 : ℝ)) * Y
      = (1 / 2 ^ 200) * (Y * (P * t)⁻¹) := by
        rw [ht25, show (2 : ℝ) ^ (-200 : ℤ) = 1 / 2 ^ 200 by norm_num]; ring
    _ ≤ (1 / 8) * (1 / 2 ^ 188) * (Y * (P * t)⁻¹) :=
        mul_le_mul_of_nonneg_right (by norm_num) hK
    _ ≤ (1 / 8) * (β * P) * (Y * (P * t)⁻¹) := by gcongr
    _ = Y / 8 * (β / t) := by rw [hβt]; ring
    _ ≤ X * (1 - 2 / t) * (β / t) := by
        refine mul_le_mul_of_nonneg_right (by linarith [hhalf, hXdef]) ?_
        rw [hβt]
        exact mul_nonneg (le_trans (by positivity) hβP) (by positivity)
    _ = X * (1 - 2 / t) * β / t := by ring
    _ ≤ (F.card : ℝ) := hcard
    _ ≤ ((BandSet Y).ncard : ℝ) := by exact_mod_cast hnat

theorem band_density_of_seed7 (hσ : σ.Engine7) {H c e M r : ℕ}
    (hlarge : 2 ^ 127 ≤ c) (hodd : Odd M) (hlow : 2 ^ 66176 < M)
    (hup : M < 2 ^ H) (hr : collatzAccel^[r] M = 1) (hZ : (8763 / 10000 : ℝ) ≤ σ.Z 0 M)
    (hc1 : σ.aR 1 ≤ c + 1) (hc2 : (3 * r + 2 : ℝ) ≤ c / 100000000) (he1 : 5 + c + H ≤ 2 ^ e)
    (he2 : 212 + 3 * H ≤ 2 ^ e) (N : ℕ) :
    ⌊(1 / 2 ^ 2 ^ e : ℚ) * N⌋₊ ≤
    #{n ∈ range N | N < 5 * n ∧ Odd n ∧ ReachWithin collatz 1 n ⌊(10.42818 : ℝ) * Real.log n⌋₊ ∧
      ReachWithin collatzAccel 1 n ⌊(3.47606 : ℝ) * Real.log n⌋₊} := by
  classical
  have hM10 : 2 ^ 10 ≤ M :=
    (lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) (by norm_num)) hlow).le
  have hper : ¬ TPeriodic M :=
    not_tPeriodic_of_collatzAccel hodd (lt_of_lt_of_le (by norm_num) hM10) hr
  obtain ⟨k, hk, hkr⟩ := collatz_iterate_of_collatzAccel_iterate hodd hr
  rw [mul_one] at hkr
  set D : ℝ := 2 ^ 2 ^ e with hDdef
  have hD : 0 < D := by positivity
  have hcastq : (((1 / 2 ^ 2 ^ e : ℚ) * N : ℚ) : ℝ) = N / D := by
    rw [hDdef]; push_cast; ring
  have hfl : ⌊(1 / 2 ^ 2 ^ e : ℚ) * N⌋₊ = ⌊(N : ℝ) / D⌋₊ := by
    rw [← hcastq, ← Int.floor_toNat, ← Int.floor_toNat, Rat.floor_cast]
  rw [hfl]
  rcases lt_or_ge (N : ℝ) D with hN | hN
  · exact (Nat.floor_eq_zero.2 (by rw [div_lt_one hD]; exact hN)).trans_le (Nat.zero_le _)
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hodd.pos
  have hMH : (M : ℝ) ≤ 2 ^ H := by exact_mod_cast hup.le
  have hY : (2 : ℝ) ^ (c + 3) * M ≤ N := by
    calc (2 : ℝ) ^ (c + 3) * M ≤ 2 ^ (c + 3) * 2 ^ H := by gcongr
      _ = 2 ^ (c + 3 + H) := by rw [pow_add (2 : ℝ) (c + 3) H]
      _ ≤ D := pow_le_pow_right₀ (by norm_num) (by omega)
      _ ≤ N := hN
  have hcount := band_count_of_seed7 hσ hlarge hodd hM10 hper hZ hr hk hkr hc1 hc2 hY
  set A := (M : ℝ) ^ (25 / 11 : ℝ) with hAdef
  have hA : 0 < A := Real.rpow_pos_of_pos hM0 _
  have hMA : A ≤ (2 : ℝ) ^ (3 * H) := by
    calc A ≤ (M : ℝ) ^ ((3 : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hodd.pos) (by norm_num)
      _ = (M : ℝ) ^ 3 := Real.rpow_natCast _ _
      _ ≤ ((2 : ℝ) ^ H) ^ 3 := pow_le_pow_left₀ hM0.le hMH 3
      _ = 2 ^ (3 * H) := by rw [← pow_mul, mul_comm]
  have hDA : 2 ^ 200 * A ≤ D := by
    calc 2 ^ 200 * A ≤ 2 ^ 200 * 2 ^ (3 * H) := by gcongr
      _ = 2 ^ (200 + 3 * H) := by rw [pow_add]
      _ ≤ D := pow_le_pow_right₀ (by norm_num) (by omega)
  have hset : BandSet (N : ℝ) = ((range N).filter fun n => N < 5 * n ∧ Odd n ∧
      ReachWithin collatz 1 n ⌊(10.42818 : ℝ) * Real.log n⌋₊ ∧
      ReachWithin collatzAccel 1 n ⌊(3.47606 : ℝ) * Real.log n⌋₊ : Finset ℕ) := by
    ext n
    simp only [BandSet, Set.mem_ofPred_eq, Finset.mem_coe, mem_filter, mem_range, Nat.cast_lt]
  rw [hset, Set.ncard_coe_finset] at hcount
  refine Nat.floor_le_of_le (le_trans ?_ hcount)
  calc (N : ℝ) / D ≤ N / (2 ^ 200 * A) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hDA
    _ = 2 ^ (-200 : ℤ) * (M : ℝ) ^ (-(25 / 11 : ℝ)) * N := by
        rw [Real.rpow_neg hM0.le, ← hAdef, show (2 : ℝ) ^ (-200 : ℤ) = 1 / 2 ^ 200 by norm_num]
        field_simp

theorem band_density_of_formAq7 (hσ : σ.Engine7) {H R c e : ℕ}
    (hlarge : 2 ^ 127 ≤ c) (hA : FormAq σ.q H R)
    (hc1 : σ.aR 1 ≤ c + 1) (hc2 : (3 * R + 2 : ℝ) ≤ c / 100000000) (he1 : 5 + c + H ≤ 2 ^ e)
    (he2 : 212 + 3 * H ≤ 2 ^ e) (N : ℕ) :
    ⌊(1 / 2 ^ 2 ^ e : ℚ) * N⌋₊ ≤
    #{n ∈ range N | N < 5 * n ∧ Odd n ∧ ReachWithin collatz 1 n ⌊(10.42818 : ℝ) * Real.log n⌋₊ ∧
      ReachWithin collatzAccel 1 n ⌊(3.47606 : ℝ) * Real.log n⌋₊} := by
  obtain ⟨y₀, hy₀⟩ := exists_Z0fun_ge7 hσ
  obtain ⟨M, r, hodd, hlow, hup, hrR, hreach, hres⟩ := hA y₀
  have hZ : (8763 / 10000 : ℝ) ≤ σ.Z 0 M := by
    rw [Z_zero_eq7 hσ M, hres]
    exact hy₀
  have hc2' : (3 * r + 2 : ℝ) ≤ c / 100000000 := by
    have : (r : ℝ) ≤ R := by exact_mod_cast hrR
    linarith
  exact band_density_of_seed7 hσ hlarge hodd hlow hup hreach hZ hc1 hc2' he1 he2 N

end CollatzPosDens.Level.FixedTime.Sched
end
