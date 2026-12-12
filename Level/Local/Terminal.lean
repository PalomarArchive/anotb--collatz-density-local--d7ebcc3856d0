module

public import Level.Local.Propagation

/-!
# The last partial block

Adapted from Level.FixedTime.Terminal. The numerical hypotheses and the
mixing estimate are supplied by the reduced schedule.
-/

@[expose] public section
open Finset
namespace CollatzPosDens.Level.FixedTime.Sched
variable {σ : Sched}

theorem zeta_ge_one7 (hσ : σ.Engine7) {J : ℕ} (hJ : 1 ≤ J) : 1 ≤ σ.zeta J := by
  have hh := hσ.hoeff J hJ
  have hL3 : 0 < L3 := lt_trans one_pos one_lt_L3
  have hs := Real.sqrt_nonneg ((σ.mT J : ℝ) * Real.log 2 * (σ.lmax J / mu))
  have h0 : 0 ≤ mu * σ.zeta J - mu - σ.mT J := le_trans (mul_nonneg hL3.le hs) hh
  have hm0 : (0 : ℝ) ≤ σ.mT J := Nat.cast_nonneg _
  have hmu := mu_pos
  by_contra hlt
  push Not at hlt
  have : mu * σ.zeta J < mu * 1 := mul_lt_mul_of_pos_left hlt hmu
  linarith

theorem one_sub_bmass_FTJ_le7 (hσ : σ.Engine7) {J : ℕ} (hJ : 1 ≤ J) {X : ℝ} {t d : ℕ}
    (hℓ1 : 1 ≤ σ.ell J X t d) (hℓ2 : σ.ell J X t d ≤ σ.lmax J) :
    1 - bmass (σ.FTJ J X t d) ≤ 5 / 2 * 2 ^ (-(σ.mT J : ℤ)) := by
  set ℓ := σ.ell J X t d with hℓ
  set m := σ.mT J with hm
  have hmu := mu_pos
  have hmu1 := mu_lt_one
  have hL3 : 0 < L3 := lt_trans one_pos one_lt_L3
  have hlm := hσ.lmax_ge J hJ
  have hz := hσ.zeta_le J hJ
  have hh := hσ.hoeff J hJ
  have hz1 := zeta_ge_one7 hσ hJ
  set N := σ.Ncap J ℓ with hNdef
  have hx0 : 0 ≤ ℓ / mu + σ.zeta J := by positivity
  have hNhi : (N : ℝ) ≤ ℓ / mu + σ.zeta J := Nat.floor_le hx0
  have hNlo : ℓ / mu + σ.zeta J < N + 1 := Nat.lt_floor_add_one _
  have hℓmu : ℓ ≤ ℓ / mu := by
    rw [le_div_iff₀ hmu]
    nlinarith
  have hN1 : 1 ≤ N := by
    have : (1 : ℝ) < N + 1 := by linarith
    have : (0 : ℝ) < N := by linarith
    exact_mod_cast this
  have hmuN : mu * (ℓ / mu) = ℓ := by field_simp
  set s := √((m : ℝ) * Real.log 2 * (σ.lmax J / mu)) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hxs : L3 * s ≤ mu * N - ℓ - m := by
    have : mu * (ℓ / mu + σ.zeta J - 1) ≤ mu * N := by
      apply mul_le_mul_of_nonneg_left _ hmu.le
      linarith
    nlinarith
  have hx : 0 ≤ mu * N - ℓ - m := le_trans (mul_nonneg hL3.le hs0) hxs
  have hxL : s ≤ (mu * N - ℓ - m) / L3 := by
    rw [le_div_iff₀ hL3]
    linarith
  have hsq : (m : ℝ) * Real.log 2 * (σ.lmax J / mu) ≤ ((mu * N - ℓ - m) / L3) ^ 2 := by
    have h1 : s ^ 2 = (m : ℝ) * Real.log 2 * (σ.lmax J / mu) :=
      Real.sq_sqrt (by have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity)
    rw [← h1]
    exact pow_le_pow_left₀ hs0 hxL 2
  have hN2 : (N : ℝ) ≤ 2 * (σ.lmax J / mu) := by
    have : ℓ / mu ≤ σ.lmax J / mu := div_le_div_of_nonneg_right hℓ2 hmu.le
    linarith
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hexp : Real.exp (-2 * ((mu * N - ℓ - m) / L3) ^ 2 / N) ≤ 2 ^ (-(m : ℤ)) := by
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have e : (2 : ℝ) ^ (-(m : ℤ)) = Real.exp (-(m * Real.log 2)) := by
      rw [zpow_neg, zpow_natCast, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num)]
    rw [e]
    apply Real.exp_le_exp.2
    rw [neg_mul, neg_div, neg_le_neg_iff, le_div_iff₀ hNpos]
    have hm0 : (0 : ℝ) ≤ m * Real.log 2 := by positivity
    nlinarith
  have hD := one_sub_bmass_FT_le hℓ1 hN1 hx
  have e2 : (2 : ℝ) ^ (-(m : ℤ) - 1) = 2 ^ (-(m : ℤ)) / 2 := by
    rw [zpow_sub₀ (by norm_num), zpow_one]
  have hFTJ : σ.FTJ J X t d = FT ℓ N m := rfl
  rw [hFTJ]
  rw [e2] at hD
  linarith

theorem ones_le_dT7 (hσ : σ.Engine7) {J : ℕ} (hJ : 1 ≤ J) {X : ℝ} {t d : ℕ}
    (hℓ1 : 1 ≤ σ.ell J X t d) (hℓ2 : σ.ell J X t d ≤ σ.lmax J) {v : BWord}
    (hv : v ∈ σ.FTJ J X t d) : ones v ≤ σ.dT J := by
  have hmu := mu_pos
  have hmu1 := mu_lt_one
  have hL3 : 0 < L3 := lt_trans one_pos one_lt_L3
  have hz1 := zeta_ge_one7 hσ hJ
  have h := ones_le_of_mem_FT hv
  have hx0 : 0 ≤ σ.ell J X t d / mu + σ.zeta J := by
    have : 0 ≤ σ.ell J X t d := by linarith
    positivity
  have hN : (σ.Ncap J (σ.ell J X t d) : ℝ) ≤ σ.ell J X t d / mu + σ.zeta J := Nat.floor_le hx0
  have hm1 : 0 ≤ 1 / mu - 1 := by
    have : 1 ≤ 1 / mu := by rw [le_div_iff₀ hmu]; linarith
    linarith
  have hb : (σ.Ncap J (σ.ell J X t d) : ℝ) - σ.ell J X t d ≤
      σ.lmax J * (1 / mu - 1) + σ.zeta J := by
    have e : σ.ell J X t d / mu - σ.ell J X t d = σ.ell J X t d * (1 / mu - 1) := by
      field_simp
    have := mul_le_mul_of_nonneg_right hℓ2 hm1
    linarith
  have h2 := hσ.dT_ge J hJ
  have : (ones v : ℝ) ≤ σ.dT J := h.trans ((div_le_div_of_nonneg_right hb hL3.le).trans h2)
  exact_mod_cast this

theorem residueAvg_abs_termDiff_le7 (hσ : σ.Engine7) {J : ℕ} (hJ : 1 ≤ J) {X : ℝ} {t d : ℕ}
    (hℓ1 : 1 ≤ σ.ell J X t d) (hℓ2 : σ.ell J X t d ≤ σ.lmax J) :
    residueAvg (σ.k J + σ.dT J) (fun y => |∑ v ∈ σ.FTJ J X t d,
        bT (σ.k J + σ.dT J) (σ.k J) v (refDensity (σ.k J)) y -
        refDensity (σ.k J) (residueReduction (Nat.le_add_right _ _) y)|) ≤
      2 * mix7 (σ.k J) + 5 / 2 * 2 ^ (-(σ.mT J : ℤ)) := by
  have h := transfer7 hσ.smooth
    (bPrefixFree_FT (σ.ell J X t d) (σ.Ncap J (σ.ell J X t d)) (σ.mT J) :
      BPrefixFree (σ.FTJ J X t d)) (hσ.gate J) (Q := σ.k J + σ.dT J)
    (fun v hv => by have := ones_le_dT7 hσ hJ hℓ1 hℓ2 hv; omega) (hσ.gate J)
    (Nat.le_add_right _ _)
  have h2 := one_sub_bmass_FTJ_le7 hσ hJ hℓ1 hℓ2
  have hFTJ : σ.FTJ J X t d = FT (σ.ell J X t d) (σ.Ncap J (σ.ell J X t d)) (σ.mT J) := rfl
  rw [hFTJ] at h2 ⊢
  linarith

theorem abs_Zterm_sub_Z_le7 (hσ : σ.Engine7) {t : ℕ} (ht : 2 ^ 10 ≤ t) {J : ℕ} (hJ : 1 ≤ J)
    {X : ℝ} (hX : σ.Reachable J X t) : |σ.Zterm J X t - σ.Z J t| ≤ σ.Tm7 J := by
  set Q := σ.k J + σ.dT J with hQ
  set k := σ.k J with hk
  have hkQ : k ≤ Q := Nat.le_add_right _ _
  set f : ℕ → ResidueGroup Q → ℝ := fun d y => ∑ v ∈ σ.FTJ J X t d, bT Q k v (refDensity k) y -
      refDensity k (residueReduction hkQ y) with hf
  have ht1 : 1 ≤ t := le_trans Nat.one_le_two_pow ht
  have hdiff : σ.Zterm J X t - σ.Z J t = ∑ w ∈ σ.fam J, (if BValid (t : ℚ) w then
      (bwt w : ℝ) * f (ones w) ((bsrc w t).num : ResidueGroup Q) else 0) := by
    unfold Zterm Z
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun w hw => ?_
    obtain ⟨-, h1, h2, -⟩ := mem_fam7 hσ hw
    obtain ⟨hl1, hl2⟩ := hX.2 (ones w) h1 h2
    by_cases hv : BValid (t : ℚ) w
    · simp only [ite_eq_left hv]
      obtain ⟨s, hs⟩ := bvalid_iff_exists_int.1 hv
      have e1 : ∑ v ∈ σ.FTJ J X t (ones w), bterm k (bsrc w t) v =
          ∑ v ∈ σ.FTJ J X t (ones w), bT Q k v (refDensity k) (s : ResidueGroup Q) := by
        rw [hs]
        refine sum_congr rfl fun v hv' => ?_
        have h1 : k + ones v ≤ Q := by have := ones_le_dT7 hσ hJ hl1 hl2 hv'; omega
        rw [bT_intCast h1]
        rfl
      have e2 : bterm k (t : ℚ) w = (bwt w : ℝ) * refDensity k (s : ResidueGroup k) := by
        rw [bterm, ite_eq_left hv, hs, Rat.num_intCast]
      rw [e1, e2, hs, Rat.num_intCast, hf]
      simp only [residueReduction_intCast]
      ring
    · simp only [ite_eq_right hv, bterm, sub_zero]
  have hpk : ∀ d ∈ Icc (σ.dminF J) (σ.dmaxF J),
      ∑ w ∈ (σ.fam J).filter (fun w => ones w = d), (if BValid (t : ℚ) w then
        (bwt w : ℝ) * |f (ones w) ((bsrc w t).num : ResidueGroup Q)| else 0) ≤
      (3 / 4 + 2 ^ (-39 : ℤ)) * (2 * mix7 k + 5 / 2 * 2 ^ (-(σ.mT J : ℤ))) := by
    intro d hd
    obtain ⟨hd1, hd2⟩ := mem_Icc.1 hd
    obtain ⟨hl1, hl2⟩ := hX.2 d hd1 hd2
    have hre : ∑ w ∈ (σ.fam J).filter (fun w => ones w = d), (if BValid (t : ℚ) w then
        (bwt w : ℝ) * |f (ones w) ((bsrc w t).num : ResidueGroup Q)| else 0) =
        ∑ w ∈ (σ.fam J).filter (fun w => ones w = d), (if BValid (t : ℚ) w then
        (bwt w : ℝ) * |f d ((bsrc w t).num : ResidueGroup Q)| else 0) :=
      sum_congr rfl fun w hw => by rw [(mem_filter.1 hw).2]
    rw [hre]
    have hcls := class_sum_le (Q := Q) (S := σ.S J) (d := d) ht1
      (A' := 3 / 4 + 2 ^ (-100 : ℤ)) (by positivity) ((σ.fam J).filter (fun w => ones w = d))
      (fun w hw => by
        obtain ⟨hw1, hw2⟩ := mem_filter.1 hw
        obtain ⟨h1, -, -, h4⟩ := mem_fam7 hσ hw1
        exact ⟨h1, hw2, h4⟩) (f d)
    have hT : residueAvg Q (fun y => |f d y|) ≤
        2 * mix7 k + 5 / 2 * 2 ^ (-(σ.mT J : ℤ)) :=
      residueAvg_abs_termDiff_le7 hσ hJ hl1 hl2
    have hnn : 0 ≤ residueAvg Q (fun y => |f d y|) := by
      unfold residueAvg
      exact mul_nonneg (by positivity) (sum_nonneg fun y _ => abs_nonneg _)
    have hp : (3 : ℝ) ^ (Q + d) * 2 ^ 40 ≤ 2 ^ σ.S J := by
      have h1 : (3 : ℕ) ^ (Q + d) ≤ 3 ^ (σ.k J + σ.dT J + σ.dmaxF J) :=
        Nat.pow_le_pow_right (by norm_num) (by rw [hQ]; omega)
      exact_mod_cast (Nat.mul_le_mul_right _ h1).trans (hσ.tpack J hJ)
    have e : (2 : ℝ) ^ (-40 : ℤ) = 1 / 2 ^ 40 := by norm_num
    have hq : (3 : ℝ) ^ (Q + d) / 2 ^ σ.S J ≤ 2 ^ (-40 : ℤ) := by
      rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have hA : (3 / 4 + 2 ^ (-100 : ℤ) + 2 ^ (-40 : ℤ) : ℝ) ≤ 3 / 4 + 2 ^ (-39 : ℤ) := by norm_num
    calc _ ≤ _ := hcls
      _ ≤ (3 / 4 + 2 ^ (-39 : ℤ)) * residueAvg Q (fun y => |f d y|) :=
          mul_le_mul_of_nonneg_right (by linarith) hnn
      _ ≤ _ := mul_le_mul_of_nonneg_left hT (by positivity)
  have hbound : ∑ w ∈ σ.fam J, (if BValid (t : ℚ) w then
      (bwt w : ℝ) * |f (ones w) ((bsrc w t).num : ResidueGroup Q)| else 0) ≤
      σ.W J * ((3 / 4 + 2 ^ (-39 : ℤ)) * (2 * mix7 k + 5 / 2 * 2 ^ (-(σ.mT J : ℤ)))) := by
    rw [← sum_fiberwise_of_maps_to (s := σ.fam J) (t := Icc (σ.dminF J) (σ.dmaxF J))
      (g := ones) (fun w hw => by
        obtain ⟨-, h1, h2, -⟩ := mem_fam7 hσ hw
        exact mem_Icc.2 ⟨h1, h2⟩)]
    refine (sum_le_sum hpk).trans ?_
    rw [sum_const, nsmul_eq_mul]
    have hMk : 0 ≤ mix7 k := by unfold mix7; positivity
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have : (Icc (σ.dminF J) (σ.dmaxF J)).card ≤ σ.W J := by
      rw [Nat.card_Icc]
      unfold W
      omega
    exact_mod_cast this
  have habs : |∑ w ∈ σ.fam J, (if BValid (t : ℚ) w then
      (bwt w : ℝ) * f (ones w) ((bsrc w t).num : ResidueGroup Q) else 0)| ≤
      ∑ w ∈ σ.fam J, (if BValid (t : ℚ) w then
      (bwt w : ℝ) * |f (ones w) ((bsrc w t).num : ResidueGroup Q)| else 0) := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun w _ => ?_)
    split_ifs
    · rw [abs_mul, abs_of_pos (by exact_mod_cast bwt_pos w)]
    · simp
  have hW : (σ.W J : ℝ) * 2 ^ (-(σ.mT J : ℤ)) ≤ 2 ^ (-100 : ℤ) := by
    have h := hσ.mT_ge J hJ
    rw [zpow_neg, zpow_natCast, zpow_neg, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    have e : ((2 : ℝ) ^ (100 : ℤ))⁻¹ * 2 ^ σ.mT J = 2 ^ σ.mT J / 2 ^ 100 := by
      rw [zpow_ofNat]
      ring
    rw [e, le_div_iff₀ (by positivity)]
    exact h
  have hc : (5 / 2 : ℝ) * 2 ^ (-100 : ℤ) ≤ 2 ^ (-98 : ℤ) := by norm_num
  rw [hdiff]
  refine habs.trans (hbound.trans ?_)
  unfold Tm7
  have hW0 : (0 : ℝ) ≤ σ.W J := by positivity
  have hpos : (0 : ℝ) < 3 / 4 + 2 ^ (-39 : ℤ) := by positivity
  have key : (σ.W J : ℝ) * (2 * mix7 k + 5 / 2 * 2 ^ (-(σ.mT J : ℤ))) ≤
      2 * σ.W J * mix7 k + 2 ^ (-98 : ℤ) := by
    have e : (σ.W J : ℝ) * (2 * mix7 k + 5 / 2 * 2 ^ (-(σ.mT J : ℤ))) =
        2 * σ.W J * mix7 k + 5 / 2 * ((σ.W J : ℝ) * 2 ^ (-(σ.mT J : ℤ))) := by ring
    rw [e]
    have h5 := mul_le_mul_of_nonneg_left hW (by norm_num : (0 : ℝ) ≤ 5 / 2)
    exact (add_le_add_iff_left _).2 (h5.trans hc)
  calc (σ.W J : ℝ) * ((3 / 4 + 2 ^ (-39 : ℤ)) * (2 * mix7 k + 5 / 2 *
        2 ^ (-(σ.mT J : ℤ))))
      = (3 / 4 + 2 ^ (-39 : ℤ)) * ((σ.W J : ℝ) * (2 * mix7 k + 5 / 2 *
          2 ^ (-(σ.mT J : ℤ)))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left key hpos.le

end CollatzPosDens.Level.FixedTime.Sched
end
