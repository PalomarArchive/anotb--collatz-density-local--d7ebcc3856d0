module

public import Level.Local.Terminal

/-!
# Census at the reduced conductor

Adapted from Level.FixedTime.Census. The numerical hypotheses and the
mixing estimate are supplied by the reduced schedule.
-/

@[expose] public section
open Finset
namespace CollatzPosDens.Level.FixedTime.Sched
variable {σ : Sched}

theorem length_le_of_mem_FTJ7 (hσ : σ.Engine7) {J : ℕ} (hJ : 1 ≤ J) {X : ℝ} {t d : ℕ}
    (hℓ1 : 1 ≤ σ.ell J X t d) (hℓ2 : σ.ell J X t d ≤ σ.lmax J) {v : BWord}
    (hv : v ∈ σ.FTJ J X t d) : (v.length : ℝ) ≤ σ.lmax J / mu + σ.zeta J := by
  have hmu := mu_pos
  have hz1 := zeta_ge_one7 hσ hJ
  have hvN : v.length ≤ σ.Ncap J (σ.ell J X t d) := (mem_FT.1 hv).1
  have hx0 : 0 ≤ σ.ell J X t d / mu + σ.zeta J := by
    have : 0 ≤ σ.ell J X t d := by linarith
    positivity
  have hN : (σ.Ncap J (σ.ell J X t d) : ℝ) ≤ σ.ell J X t d / mu + σ.zeta J := Nat.floor_le hx0
  have h1 : (v.length : ℝ) ≤ σ.Ncap J (σ.ell J X t d) := by exact_mod_cast hvN
  have h2 : σ.ell J X t d / mu ≤ σ.lmax J / mu := div_le_div_of_nonneg_right hℓ2 hmu.le
  linarith

theorem pairSrc_mul_t7 (hσ : σ.Engine7) {t : ℕ} (ht : 2 ^ 10 ≤ t) {J : ℕ} (hJ : 1 ≤ J) {X : ℝ}
    (hX : σ.Reachable J X t) {p : BWord × BWord} (hp : p ∈ σ.termPairs J X t) :
    ∃ A : ℝ, 1 ≤ A ∧ A < 4 ∧ (pairSrc p t : ℝ) * t = X * A * (t - boff (p.1 ++ p.2)) ∧
      0 ≤ (boff (p.1 ++ p.2) : ℝ) ∧
      (boff (p.1 ++ p.2) : ℝ) ≤ 3 / 4 + 2 ^ (-100 : ℤ) + 2 ^ (-10 : ℤ) := by
  obtain ⟨hw, hv, -, -, hov⟩ := mem_termPairs.1 hp
  obtain ⟨hwl, hd1, hd2, hwoff⟩ := mem_fam7 hσ hw
  obtain ⟨hX0, hXr⟩ := hX
  obtain ⟨hl1, hl2⟩ := hXr (ones p.1) hd1 hd2
  obtain ⟨-, hFP, -⟩ := mem_FT.1 hv
  have hvlen := length_le_of_mem_FTJ7 hσ hJ hl1 hl2 hv
  set d := ones p.1 with hd
  set ℓ := σ.ell J X t d with hℓ
  set o := ovs p.2 ℓ with ho
  have ho0 : 0 ≤ o := by rw [ho, ovs]; linarith [hFP.2.1]
  have ht0 : (0 : ℝ) < t := by
    have : 0 < t := lt_of_lt_of_le (by positivity) ht
    exact_mod_cast this
  have harg : 0 < X * 3 ^ d / (t * 2 ^ σ.S J) := by positivity
  have h2l : (2 : ℝ) ^ ℓ = X * 3 ^ d / (t * 2 ^ σ.S J) :=
    Real.rpow_logb (by norm_num) (by norm_num) harg
  have hY : Yv p.2 = ℓ + o := by rw [ho, ovs]; ring
  have h2o : (2 : ℝ) ^ Yv p.2 = 2 ^ ℓ * 2 ^ o := by rw [hY, Real.rpow_add (by norm_num)]
  have hA1 : (1 : ℝ) ≤ 2 ^ o := Real.one_le_rpow (by norm_num) ho0
  have hA4 : (2 : ℝ) ^ o < 4 := by
    have := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hov
    rwa [show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num] at this
  have hA0 : (0 : ℝ) < 2 ^ o := by positivity
  have haff := affine_identity (p.1 ++ p.2) (t : ℚ)
  have haffR : (t : ℝ) = (bwt (p.1 ++ p.2) : ℝ) * (pairSrc p t : ℝ) +
      (boff (p.1 ++ p.2) : ℝ) := by
    have := congrArg (fun x : ℚ => (x : ℝ)) haff
    push_cast at this
    exact this
  have key : (3 : ℝ) ^ ones p.2 / 2 ^ p.2.length = 1 / (2 ^ ℓ * 2 ^ o) := by
    rw [← h2o, two_rpow_Yv]
    field_simp
  have hbwt : (bwt (p.1 ++ p.2) : ℝ) = t / (X * 2 ^ o) := by
    rw [bwt_append]
    push_cast
    simp only [bwt]
    push_cast
    rw [hwl, key, h2l]
    field_simp
    try rfl
  have hmain : (t / (X * 2 ^ o)) * (pairSrc p t : ℝ) = t - boff (p.1 ++ p.2) := by
    rw [← hbwt]
    linarith
  refine ⟨2 ^ o, hA1, hA4, ?_, ?_, ?_⟩
  · calc (pairSrc p t : ℝ) * t = X * 2 ^ o * ((t / (X * 2 ^ o)) * (pairSrc p t : ℝ)) := by
          field_simp
      _ = _ := by rw [hmain]
  · exact_mod_cast boff_nonneg _
  · rw [boff_append]
    push_cast
    have hb2 : (boff p.2 : ℝ) ≤ 3 ^ p.2.length / 2 ^ p.2.length := by
      have h := boff_le p.2
      have h' : (boff p.2 : ℝ) ≤ (3 / 2) ^ p.2.length - 1 := by
        have h'' := (Rat.cast_le (K := ℝ)).2 h
        push_cast at h''
        exact h''
      rw [← div_pow]
      linarith
    have hb0 : (0 : ℝ) ≤ boff p.2 := by exact_mod_cast boff_nonneg _
    have hw1 : (bwt p.1 : ℝ) ≤ 3 ^ σ.dmaxF J / 2 ^ σ.S J := by
      simp only [bwt]
      push_cast
      rw [hwl]
      exact div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hd2) (by positivity)
    have htoff := hσ.toff J hJ p.2.length hvlen
    have htoffR : (3 : ℝ) ^ p.2.length * 3 ^ σ.dmaxF J * 2 ^ 10 ≤
        2 ^ p.2.length * 2 ^ σ.S J := by exact_mod_cast htoff
    have hprod : (bwt p.1 : ℝ) * boff p.2 ≤ 2 ^ (-10 : ℤ) := by
      calc (bwt p.1 : ℝ) * boff p.2 ≤ 3 ^ σ.dmaxF J / 2 ^ σ.S J *
            (3 ^ p.2.length / 2 ^ p.2.length) :=
            mul_le_mul hw1 hb2 hb0 (by positivity)
        _ ≤ 2 ^ (-10 : ℤ) := by
            rw [show (2 : ℝ) ^ (-10 : ℤ) = 1 / 2 ^ 10 by norm_num, div_mul_div_comm,
              div_le_div_iff₀ (by positivity) (by positivity)]
            linarith
    have h1 := hwoff
    generalize (2 : ℝ) ^ (-100 : ℤ) = a at h1 ⊢
    generalize (2 : ℝ) ^ (-10 : ℤ) = c at hprod ⊢
    linarith

theorem pair_window7 (hσ : σ.Engine7) {t : ℕ} (ht : 2 ^ 10 ≤ t) {J : ℕ} (hJ : 1 ≤ J) {X : ℝ}
    (hX : σ.Reachable J X t) {p : BWord × BWord} (hp : p ∈ σ.termPairs J X t) :
    X * (1 - 2 / t) ≤ ((pairSrc p t).num : ℝ) ∧ ((pairSrc p t).num : ℝ) < 4 * X := by
  obtain ⟨A, hA1, hA4, hid, hb0, hb1⟩ := pairSrc_mul_t7 hσ ht hJ hX hp
  have hX0 := hX.1
  have hnum : ((pairSrc p t).num : ℝ) = (pairSrc p t : ℝ) := by
    have h := pairSrc_eq_num hp
    exact_mod_cast h.symm
  rw [hnum]
  have ht0 : (0 : ℝ) < t := by
    have : 0 < t := lt_of_lt_of_le (by positivity) ht
    exact_mod_cast this
  have ht2 : (2 : ℝ) ^ 10 ≤ t := by exact_mod_cast ht
  have hb1' : (boff (p.1 ++ p.2) : ℝ) ≤ 1 := by
    have : (3 / 4 + 2 ^ (-100 : ℤ) + 2 ^ (-10 : ℤ) : ℝ) ≤ 1 := by norm_num
    linarith
  set b := (boff (p.1 ++ p.2) : ℝ)
  set z := (pairSrc p t : ℝ)
  constructor
  · have h1 : X * (t - 2) ≤ X * A * (t - b) := by
      have : t - 2 ≤ A * (t - b) := by nlinarith
      nlinarith
    have e : X * (1 - 2 / t) = X * (t - 2) / t := by field_simp
    rw [e, div_le_iff₀ ht0]
    linarith
  · have h1 : X * A * (t - b) < 4 * X * t := by
      have : A * (t - b) < 4 * t := by nlinarith
      nlinarith
    have : z * t < 4 * X * t := by linarith
    nlinarith

theorem three_pow_le_window7 (hσ : σ.Engine7) {t : ℕ} (ht : 2 ^ 10 ≤ t) {J : ℕ} (hJ : 1 ≤ J)
    {X : ℝ} (hX : σ.Reachable J X t) (hd : σ.dminF J ≤ σ.dmaxF J) :
    (3 : ℝ) ^ σ.k J ≤ X * (1 - 2 / t) := by
  obtain ⟨hX0, hXr⟩ := hX
  obtain ⟨hl1, -⟩ := hXr (σ.dmaxF J) hd le_rfl
  have ht0 : (0 : ℝ) < t := by
    have : 0 < t := lt_of_lt_of_le (by positivity) ht
    exact_mod_cast this
  have ht2 : (2 : ℝ) ^ 10 ≤ t := by exact_mod_cast ht
  have harg : 0 < X * 3 ^ σ.dmaxF J / (t * 2 ^ σ.S J) := by positivity
  have h2 : (2 : ℝ) ≤ X * 3 ^ σ.dmaxF J / (t * 2 ^ σ.S J) := by
    have := (Real.le_logb_iff_rpow_le (by norm_num) harg).1 hl1
    simpa using this
  have hX2 : 2 * t * 2 ^ σ.S J ≤ X * 3 ^ σ.dmaxF J := by
    rw [le_div_iff₀ (by positivity)] at h2
    linarith
  have hpack : (3 : ℝ) ^ (σ.k J + σ.dT J + σ.dmaxF J) * 2 ^ 40 ≤ 2 ^ σ.S J := by
    exact_mod_cast hσ.tpack J hJ
  have hk3 : (3 : ℝ) ^ σ.k J * 3 ^ σ.dmaxF J ≤ 2 ^ σ.S J := by
    have h1 : (3 : ℝ) ^ σ.k J * 3 ^ σ.dmaxF J ≤ 3 ^ (σ.k J + σ.dT J + σ.dmaxF J) := by
      rw [← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have h2 : (0 : ℝ) ≤ 3 ^ (σ.k J + σ.dT J + σ.dmaxF J) := by positivity
    nlinarith
  have e : X * (1 - 2 / t) = X * (t - 2) / t := by field_simp
  rw [e, le_div_iff₀ ht0]
  have h3 : (0 : ℝ) < 3 ^ σ.dmaxF J := by positivity
  have s1 : 2 * t * 2 ^ σ.S J * (t - 2) ≤ X * 3 ^ σ.dmaxF J * (t - 2) :=
    mul_le_mul_of_nonneg_right hX2 (by linarith)
  have s2 : (t : ℝ) * 2 ^ σ.S J ≤ 2 * t * 2 ^ σ.S J * (t - 2) := by
    have h2S : (0 : ℝ) ≤ t * 2 ^ σ.S J := by positivity
    have : (1 : ℝ) ≤ 2 * (t - 2) := by linarith
    nlinarith
  have s3 : (t : ℝ) * (3 ^ σ.k J * 3 ^ σ.dmaxF J) ≤ t * 2 ^ σ.S J :=
    mul_le_mul_of_nonneg_left hk3 ht0.le
  have h5 : (3 : ℝ) ^ σ.k J * t * 3 ^ σ.dmaxF J ≤ X * (t - 2) * 3 ^ σ.dmaxF J := by
    linarith
  exact le_of_mul_le_mul_right h5 h3

theorem pair_clockData7 (hσ : σ.Engine7) {t : ℕ} (ht : 2 ^ 10 ≤ t) {J : ℕ} (hJ : 1 ≤ J) {X : ℝ}
    (hX : σ.Reachable J X t) {p : BWord × BWord} (hp : p ∈ σ.termPairs J X t)
    (hscale : (2 : ℝ) ^ (2 ^ 127 : ℕ) * t ≤ ((pairSrc p t).num : ℝ)) :
    BValid (t : ℚ) (p.1 ++ p.2) ∧ (p.1 ++ p.2).getLast? = some true ∧
      0 ≤ (boff (p.1 ++ p.2) : ℝ) ∧ (boff (p.1 ++ p.2) : ℝ) ≤ 1 ∧
      ∃ Δ : ℝ, (2 * ones (p.1 ++ p.2) : ℝ) ≤ (p.1 ++ p.2).length + 2 * Δ ∧
        Δ ≤ 2 ^ (-52 : ℤ) * Real.logb 2 (((pairSrc p t).num : ℝ) / t) := by
  obtain ⟨hw, hv, hvw, hvv, -⟩ := mem_termPairs.1 hp
  obtain ⟨hwl, hd1, hd2, -⟩ := mem_fam7 hσ hw
  obtain ⟨A, -, -, -, hb0, hb1⟩ := pairSrc_mul_t7 hσ ht hJ hX hp
  have hwin := (pair_window7 hσ ht hJ hX hp).1
  have hX0 := hX.1
  obtain ⟨hl1, hl2⟩ := hX.2 (ones p.1) hd1 hd2
  obtain ⟨-, hFP, -⟩ := mem_FT.1 hv
  have hmu := mu_pos
  have hL3 : 0 < L3 := lt_trans one_pos one_lt_L3
  have hz1 := zeta_ge_one7 hσ hJ
  set ℓ := σ.ell J X t (ones p.1) with hℓ
  have hvlen : (p.2.length : ℝ) ≤ ℓ / mu + σ.zeta J := by
    have hvN : p.2.length ≤ σ.Ncap J ℓ := (mem_FT.1 hv).1
    have hx0 : 0 ≤ ℓ / mu + σ.zeta J := by
      have : 0 ≤ ℓ := by linarith
      positivity
    have hN : (σ.Ncap J ℓ : ℝ) ≤ ℓ / mu + σ.zeta J := Nat.floor_le hx0
    have : (p.2.length : ℝ) ≤ σ.Ncap J ℓ := by exact_mod_cast hvN
    linarith
  have ht2 : (2 : ℝ) ^ 10 ≤ t := by exact_mod_cast ht
  have ht0 : (0 : ℝ) < t := lt_of_lt_of_le (by positivity) ht2
  refine ⟨?_, ?_, hb0, le_trans hb1 (by norm_num),
    (σ.dmaxF J : ℝ) - σ.S J / 2 + mu * σ.zeta J / L3, ?_, ?_⟩
  · have hval : BValid (((t : ℤ)) : ℚ) (p.1 ++ p.2) := by
      rw [bvalid_append_iff]
      push_cast
      exact ⟨hvw, hvv⟩
    simpa using hval
  · obtain ⟨q, hq⟩ := List.getLast?_eq_some_iff.1 hFP.1
    rw [hq, ← List.append_assoc]
    exact List.getLast?_eq_some_iff.2 ⟨_, rfl⟩
  · have hY := hFP.2.1
    unfold Yv at hY
    have hv2 : (ones p.2 : ℝ) - p.2.length / 2 ≤ mu * σ.zeta J / L3 := by
      rw [le_div_iff₀ hL3]
      have hmv : mu * p.2.length ≤ mu * (ℓ / mu + σ.zeta J) :=
        mul_le_mul_of_nonneg_left hvlen hmu.le
      have hmuℓ : mu * (ℓ / mu + σ.zeta J) = ℓ + mu * σ.zeta J := by field_simp
      have hm2 : mu * p.2.length = p.2.length - p.2.length * L3 / 2 := by
        simp only [mu]
        ring
      nlinarith
    have hd : (ones p.1 : ℝ) ≤ σ.dmaxF J := by exact_mod_cast hd2
    have hS : (p.1.length : ℝ) = σ.S J := by exact_mod_cast hwl
    simp only [ones_append, List.length_append]
    push_cast
    linarith
  · have hclock := hσ.clock J hJ
    have hnum : ((pairSrc p t).num : ℝ) = (pairSrc p t : ℝ) := by
      have h := pairSrc_eq_num hp
      exact_mod_cast h.symm
    -- `X ≥ 2 t 2^S / 3^dmax` from the top class
    have hdm : σ.dminF J ≤ σ.dmaxF J := hd1.trans hd2
    obtain ⟨hl1', -⟩ := hX.2 (σ.dmaxF J) hdm le_rfl
    have harg : 0 < X * 3 ^ σ.dmaxF J / (t * 2 ^ σ.S J) := by positivity
    have h2 : (2 : ℝ) ≤ X * 3 ^ σ.dmaxF J / (t * 2 ^ σ.S J) := by
      have := (Real.le_logb_iff_rpow_le (by norm_num) harg).1 hl1'
      simpa using this
    have hX2 : 2 * t * 2 ^ σ.S J ≤ X * 3 ^ σ.dmaxF J := by
      rw [le_div_iff₀ (by positivity)] at h2
      linarith
    have h3 : (0 : ℝ) < 3 ^ σ.dmaxF J := by positivity
    have hsrc : (2 : ℝ) ^ σ.S J / 3 ^ σ.dmaxF J ≤ ((pairSrc p t).num : ℝ) / t := by
      rw [div_le_div_iff₀ h3 ht0]
      have e : X * (1 - 2 / t) = X * (t - 2) / t := by field_simp
      rw [e] at hwin
      have hw' : X * (t - 2) ≤ ((pairSrc p t).num : ℝ) * t := by
        rw [div_le_iff₀ ht0] at hwin
        exact hwin
      have s1 : 2 * t * 2 ^ σ.S J * (t - 2) ≤ X * 3 ^ σ.dmaxF J * (t - 2) :=
        mul_le_mul_of_nonneg_right hX2 (by linarith)
      have s2 : X * (t - 2) * 3 ^ σ.dmaxF J ≤ ((pairSrc p t).num : ℝ) * t * 3 ^ σ.dmaxF J :=
        mul_le_mul_of_nonneg_right hw' h3.le
      have s3 : (2 : ℝ) ^ σ.S J * t * t ≤ 2 * t * 2 ^ σ.S J * (t - 2) := by
        have h2S : (0 : ℝ) ≤ 2 ^ σ.S J * t := by positivity
        have : (t : ℝ) ≤ 2 * (t - 2) := by linarith
        nlinarith
      have s4 : (2 : ℝ) ^ σ.S J * t * t ≤ ((pairSrc p t).num : ℝ) * 3 ^ σ.dmaxF J * t := by
        nlinarith
      exact le_of_mul_le_mul_right s4 ht0
    have hlogS : Real.logb 2 ((2 : ℝ) ^ σ.S J / 3 ^ σ.dmaxF J) = σ.S J - σ.dmaxF J * L3 := by
      rw [Real.logb_div (by positivity) (by positivity), Real.logb_pow, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num)]
      simp [L3]
    have hlog : (σ.S J : ℝ) - σ.dmaxF J * L3 ≤ Real.logb 2 (((pairSrc p t).num : ℝ) / t) := by
      rw [← hlogS]
      exact Real.logb_le_logb_of_le (by norm_num) (by positivity) hsrc
    have h52 : (0 : ℝ) ≤ 2 ^ (-52 : ℤ) := by positivity
    have htall : (2:ℝ)^127 ≤ Real.logb 2 (((pairSrc p t).num : ℝ) / t) := by
      have hratio : (2:ℝ)^(2^127:ℕ) ≤ ((pairSrc p t).num:ℝ) / t :=
        (le_div_iff₀ ht0).mpr hscale
      have hh := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity) hratio
      rw [Real.logb_pow,Real.logb_self_eq_one (by norm_num)] at hh
      push_cast at hh
      norm_num at hh ⊢
      exact hh
    exact hclock.trans (mul_le_mul_of_nonneg_left (max_le htall hlog) h52)

theorem pair_weight_le7 (hσ : σ.Engine7) {t : ℕ} (ht : 2 ^ 10 ≤ t) {J : ℕ} (hJ : 1 ≤ J) {X : ℝ}
    (hX : σ.Reachable J X t) {p : BWord × BWord} (hp : p ∈ σ.termPairs J X t) :
    (bwt p.1 : ℝ) * bwt p.2 ≤ t / (X * (1 - 2 / t)) := by
  have hX' := window_pos ht hX.1
  have hwin := (pair_window7 hσ ht hJ hX hp).1
  have hnum : ((pairSrc p t).num : ℝ) = (pairSrc p t : ℝ) := by
    have h := pairSrc_eq_num hp
    exact_mod_cast h.symm
  rw [hnum] at hwin
  have haff := affine_identity (p.1 ++ p.2) (t : ℚ)
  have haffR : (t : ℝ) = (bwt (p.1 ++ p.2) : ℝ) * (pairSrc p t : ℝ) +
      (boff (p.1 ++ p.2) : ℝ) := by
    have := congrArg (fun x : ℚ => (x : ℝ)) haff
    push_cast at this
    exact this
  have hb0 : (0 : ℝ) ≤ boff (p.1 ++ p.2) := by exact_mod_cast boff_nonneg _
  have hw0 : (0 : ℝ) ≤ bwt (p.1 ++ p.2) := by exact_mod_cast (bwt_pos _).le
  have he : (bwt (p.1 ++ p.2) : ℝ) = bwt p.1 * bwt p.2 := by rw [bwt_append]; push_cast; ring
  rw [← he, le_div_iff₀ hX']
  have : (bwt (p.1 ++ p.2) : ℝ) * (X * (1 - 2 / t)) ≤ bwt (p.1 ++ p.2) * (pairSrc p t : ℝ) :=
    mul_le_mul_of_nonneg_left hwin hw0
  linarith

theorem Zterm_le_census7 (hσ : σ.Engine7) {t : ℕ} (ht : 2 ^ 10 ≤ t) (hper : ¬ TPeriodic t) {J : ℕ}
    (hJ : 1 ≤ J) {X : ℝ} (hX : σ.Reachable J X t) :
    σ.Zterm J X t ≤ 2 ^ 177 * (t : ℝ) ^ (14 / 11 : ℝ) * σ.betaTerm J X t + 2 ^ (-32 : ℤ) := by
  classical
  have ht1 : 1 ≤ t := le_trans Nat.one_le_two_pow ht
  set k := σ.k J with hk
  set filt : BWord → Finset BWord := fun w => (σ.FTJ J X t (ones w)).filter fun v =>
    BValid (t : ℚ) w ∧ BValid (bsrc w t) v ∧ ovs v (σ.ell J X t (ones w)) < 2 with hfilt
  set f : BWord × BWord → ℝ := fun p => (bwt p.1 : ℝ) * bwt p.2 * ∑' i : ℕ, ((4 : ℝ) ^ i)⁻¹ *
    refDensity k ((4 ^ i * (pairSrc p t).num + (4 ^ i - 1) / 3 : ℤ) : ResidueGroup k) with hf
  -- step 1: lifts, per word
  have hstep : σ.Zterm J X t ≤ ∑ w ∈ σ.fam J, ∑ v ∈ filt w, f (w, v) := by
    unfold Zterm
    refine sum_le_sum fun w hw => ?_
    by_cases hv : BValid (t : ℚ) w
    · rw [ite_eq_left hv]
      obtain ⟨-, h1, h2, -⟩ := mem_fam7 hσ hw
      obtain ⟨hl1, -⟩ := hX.2 (ones w) h1 h2
      obtain ⟨sw, hsw⟩ := bvalid_iff_exists_int.1 hv
      have hL := sum_bterm_le_lifts k (by linarith : (0 : ℝ) < σ.ell J X t (ones w))
        (σ.Ncap J (σ.ell J X t (ones w))) (σ.mT J) sw
      have hfeq : filt w = (FT (σ.ell J X t (ones w)) (σ.Ncap J (σ.ell J X t (ones w)))
          (σ.mT J)).filter (fun v' => BValid (sw : ℚ) v' ∧ ovs v' (σ.ell J X t (ones w)) < 2) := by
        simp only [hfilt, FTJ, hsw]
        refine filter_congr fun v _ => ?_
        simp [hv]
      have hb : (0 : ℝ) ≤ bwt w := by exact_mod_cast (bwt_pos w).le
      rw [hfeq, hsw]
      calc (bwt w : ℝ) * ∑ v ∈ σ.FTJ J X t (ones w), bterm k (sw : ℚ) v
          ≤ (bwt w : ℝ) * ∑ v' ∈ (FT (σ.ell J X t (ones w)) (σ.Ncap J (σ.ell J X t (ones w)))
              (σ.mT J)).filter (fun v' => BValid (sw : ℚ) v' ∧
                ovs v' (σ.ell J X t (ones w)) < 2),
              (bwt v' : ℝ) * ∑' i : ℕ, ((4 : ℝ) ^ i)⁻¹ * refDensity k
                ((4 ^ i * (bsrc v' sw).num + (4 ^ i - 1) / 3 : ℤ) : ResidueGroup k) :=
            mul_le_mul_of_nonneg_left hL hb
        _ = _ := by
            rw [mul_sum]
            refine sum_congr rfl fun v' _ => ?_
            simp only [hf, pairSrc, bsrc_append, hsw]
            ring
    · rw [ite_eq_right hv]
      refine sum_nonneg fun v hv' => ?_
      exact absurd (mem_filter.1 hv').2.1 hv
  -- step 2: the double sum is the sum over terminal pairs
  have hpairs : ∑ w ∈ σ.fam J, ∑ v ∈ filt w, f (w, v) = ∑ p ∈ σ.termPairs J X t, f p := by
    unfold termPairs
    rw [sum_biUnion]
    · refine sum_congr rfl fun w _ => ?_
      rw [sum_image]
      intro a _ b _ h
      exact (Prod.ext_iff.1 h).2
    · intro w _ w' _ hne
      simp only [Function.onFun]
      rw [disjoint_left]
      intro q hq hq'
      obtain ⟨v, -, rfl⟩ := mem_image.1 hq
      obtain ⟨v', -, h⟩ := mem_image.1 hq'
      exact hne (Prod.ext_iff.1 h).1.symm
  rw [hpairs] at hstep
  refine hstep.trans ?_
  rcases (σ.termPairs J X t).eq_empty_or_nonempty with h | ⟨p0, hp0⟩
  · have hb : σ.betaTerm J X t = 0 := by simp [betaTerm, h]
    rw [h, sum_empty, hb, mul_zero, zero_add]
    positivity
  have hd : σ.dminF J ≤ σ.dmaxF J := by
    obtain ⟨-, h1, h2, -⟩ := mem_fam7 hσ (mem_termPairs.1 hp0).1
    omega
  have h3k := three_pow_le_window7 hσ ht hJ hX hd
  have hX' := window_pos ht hX.1
  have ht2 : (2 : ℝ) ^ 10 ≤ t := by exact_mod_cast ht
  have h45 : 4 * X ≤ 5 * (X * (1 - 2 / t)) := by
    have ht0 : (0 : ℝ) < t := lt_of_lt_of_le (by positivity) ht2
    have : 10 / (t : ℝ) ≤ 1 := by rw [div_le_one ht0]; linarith
    have hX0 := hX.1
    have e : 5 * (X * (1 - 2 / t)) = 5 * X - X * (10 / t) := by ring
    rw [e]
    nlinarith
  have hk1 : 1 ≤ k := le_trans Nat.one_le_two_pow (hσ.gate J)
  have hcen := census_generic (k := k) (t := t) hk1 ht1 h3k (σ.termPairs J X t)
    (fun p => (bwt p.1 : ℝ) * bwt p.2) (fun p => (pairSrc p t).num)
    (fun p _ => mul_nonneg (by exact_mod_cast (bwt_pos _).le) (by exact_mod_cast (bwt_pos _).le))
    (fun p hp => pair_weight_le7 hσ ht hJ hX hp)
    (fun p hp => by
      obtain ⟨h1, h2⟩ := pair_window7 hσ ht hJ hX hp
      exact ⟨h1, by linarith⟩)
    (injOn_pairSrc ht1 hper)
  simpa only [hf, betaTerm, mul_assoc] using hcen

theorem card_src_ge7 (hσ : σ.Engine7) {t : ℕ} (ht : 2 ^ 10 ≤ t) (hper : ¬ TPeriodic t) {J : ℕ}
    (hJ : 1 ≤ J) {X : ℝ} (hX : σ.Reachable J X t) :
    X * (1 - 2 / t) * σ.betaTerm J X t / t ≤
      (((σ.termPairs J X t).image fun p => (pairSrc p t).num).card : ℝ) := by
  have ht1 : 1 ≤ t := le_trans Nat.one_le_two_pow ht
  rw [card_image_of_injOn (injOn_pairSrc ht1 hper)]
  have hX' := window_pos ht hX.1
  have ht0 : (0 : ℝ) < t := by exact_mod_cast ht1
  have hsum : σ.betaTerm J X t ≤ (σ.termPairs J X t).card * (t / (X * (1 - 2 / t))) := by
    have := sum_le_card_nsmul (σ.termPairs J X t) (fun p => (bwt p.1 : ℝ) * bwt p.2)
      (t / (X * (1 - 2 / t))) (fun p hp => pair_weight_le7 hσ ht hJ hX hp)
    rw [nsmul_eq_mul] at this
    exact this
  rw [div_le_iff₀ ht0]
  calc X * (1 - 2 / t) * σ.betaTerm J X t
      ≤ X * (1 - 2 / t) * ((σ.termPairs J X t).card * (t / (X * (1 - 2 / t)))) :=
        mul_le_mul_of_nonneg_left hsum hX'.le
    _ = (σ.termPairs J X t).card * (t / (X * (1 - 2 / t)) * (X * (1 - 2 / t))) := by ring
    _ = (σ.termPairs J X t).card * t := by rw [div_mul_cancel₀ _ hX'.ne']

end CollatzPosDens.Level.FixedTime.Sched
end
