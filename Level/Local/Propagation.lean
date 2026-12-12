module

public import Level.Local.Transfer

/-!
# Propagation through the smaller ternary levels

Adapted from Level.FixedTime.Propagation. The numerical hypotheses and the
mixing estimate are supplied by the reduced schedule.
-/

@[expose] public section
open Finset
namespace CollatzPosDens.Level.FixedTime.Sched
variable {σ : Sched}

theorem mem_fam_aux7 (hσ : σ.Engine7) {J : ℕ} {w : BWord} (hw : w ∈ σ.fam J) :
    σ.dminF J ≤ ones w ∧ ones w ≤ σ.dmaxF J ∧
      (boff w : ℝ) ≤ 3 / 4 + 1 / 2 ^ 100 - 1 / 2 ^ (100 + J) := by
  induction J generalizing w with
  | zero =>
    simp only [fam, F0, mem_filter] at hw
    obtain ⟨hb, hoff, -, -⟩ := hw
    obtain ⟨-, h1, h2⟩ := mem_blk.1 hb
    refine ⟨by simpa [dminF] using h1, by simpa [dmaxF] using h2, ?_⟩
    have : (boff w : ℝ) ≤ 3 / 4 := by
      have h := (Rat.cast_le (K := ℝ)).2 hoff
      push_cast at h
      exact h
    simp only [add_zero]
    linarith
  | succ J ih =>
    simp only [fam, mem_image, mem_product] at hw
    obtain ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩ := hw
    obtain ⟨h1, h2, h3⟩ := ih hu
    obtain ⟨hvl, hv1, hv2⟩ := mem_blk.1 hv
    have hdmin : σ.dminF (J + 1) = σ.dminF J + σ.dminB (J + 1) := by
      simp [dminF, sum_range_succ]
    have hdmax : σ.dmaxF (J + 1) = σ.dmaxF J + σ.dmaxB (J + 1) := by
      simp [dmaxF, sum_range_succ]
    refine ⟨by rw [ones_append, hdmin]; omega, by rw [ones_append, hdmax]; omega, ?_⟩
    rw [boff_append]
    push_cast
    have hwt : (bwt u : ℝ) = 3 ^ ones u / 2 ^ σ.S J := by
      rw [bwt, fam_length hu]
      push_cast
      ring
    have hbv : (boff v : ℝ) ≤ 3 ^ σ.B (J + 1) / 2 ^ σ.B (J + 1) := by
      have h := boff_le v
      rw [hvl] at h
      have h' : (boff v : ℝ) ≤ (3 / 2) ^ σ.B (J + 1) - 1 := by
        have h'' := (Rat.cast_le (K := ℝ)).2 h
        push_cast at h''
        exact h''
      rw [← div_pow]
      linarith
    have hT : (3 : ℝ) ^ (σ.dmaxF J + σ.B (J + 1)) * 2 ^ (101 + J) ≤
        2 ^ (σ.S J + σ.B (J + 1)) := by exact_mod_cast hσ.offTail J
    have hb0 : (0 : ℝ) ≤ boff v := by exact_mod_cast boff_nonneg v
    have hu3 : (3 : ℝ) ^ ones u ≤ 3 ^ σ.dmaxF J := pow_le_pow_right₀ (by norm_num) h2
    have hA : (bwt u : ℝ) * boff v ≤ 1 / 2 ^ (101 + J) := by
      calc (bwt u : ℝ) * boff v
          ≤ (3 ^ σ.dmaxF J / 2 ^ σ.S J) * (3 ^ σ.B (J + 1) / 2 ^ σ.B (J + 1)) := by
            rw [hwt]
            exact mul_le_mul ((div_le_div_iff_of_pos_right (by positivity)).2 hu3) hbv hb0
              (by positivity)
        _ = 3 ^ (σ.dmaxF J + σ.B (J + 1)) / 2 ^ (σ.S J + σ.B (J + 1)) := by
            rw [pow_add, pow_add]
            field_simp
        _ ≤ 1 / 2 ^ (101 + J) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            linarith
    have e1 : (1 : ℝ) / 2 ^ (100 + J) = 2 * (1 / 2 ^ (101 + J)) := by
      rw [show 101 + J = (100 + J) + 1 by ring, pow_succ]
      field_simp
    rw [show 100 + (J + 1) = 101 + J by ring]
    linarith

theorem mem_fam7 (hσ : σ.Engine7) {J : ℕ} {w : BWord} (hw : w ∈ σ.fam J) :
    w.length = σ.S J ∧ σ.dminF J ≤ ones w ∧ ones w ≤ σ.dmaxF J ∧
      (boff w : ℝ) ≤ 3 / 4 + 2 ^ (-100 : ℤ) := by
  obtain ⟨h1, h2, h3⟩ := mem_fam_aux7 hσ hw
  refine ⟨fam_length hw, h1, h2, ?_⟩
  have h0 : (0 : ℝ) ≤ 1 / 2 ^ (100 + J) := by positivity
  have e : (2 : ℝ) ^ (-100 : ℤ) = 1 / 2 ^ 100 := by norm_num
  rw [e]
  linarith

theorem sum_fam_succ7 (_hσ : σ.Engine7) (J : ℕ) (f : BWord → ℝ) :
    ∑ u ∈ σ.fam (J + 1), f u = ∑ w ∈ σ.fam J, ∑ v ∈ σ.blk (J + 1), f (w ++ v) := by
  rw [fam, sum_image, sum_product]
  rintro ⟨u, v⟩ huv ⟨u', v'⟩ huv' h
  simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe] at huv huv'
  have hl : u.length = u'.length := by rw [fam_length huv.1, fam_length huv'.1]
  have h' : u ++ v = u' ++ v' := h
  obtain ⟨h1, h2⟩ := List.append_inj h' hl
  rw [h1, h2]

theorem sum_blk_bterm_eq7 (_hσ : σ.Engine7) (J : ℕ) (s : ℤ) :
    ∑ v ∈ σ.blk (J + 1), bterm (σ.k (J + 1)) (s : ℚ) v =
      ∑ v ∈ σ.blk (J + 1), bT (σ.k (J + 1) + σ.dmaxB (J + 1)) (σ.k (J + 1)) v
        (refDensity (σ.k (J + 1))) (s : ResidueGroup (σ.k (J + 1) + σ.dmaxB (J + 1))) := by
  refine sum_congr rfl fun v hv => ?_
  have h1 : σ.k (J + 1) + ones v ≤ σ.k (J + 1) + σ.dmaxB (J + 1) := by
    have := (mem_blk.1 hv).2.2
    omega
  rw [bT_intCast h1]
  rfl

theorem one_sub_bmass_blk_le7 (hσ : σ.Engine7) (j : ℕ) :
    1 - bmass (σ.blk j) ≤ 2 * Real.exp (-2 * (σ.r j : ℝ) ^ 2 / σ.B j) := by
  have h := one_sub_bmass_window_le (hσ.B_pos j) (hσ.rad j)
  unfold blk dminB dmaxB winLo winHi
  exact h

theorem abs_Z_succ_sub_le7 (hσ : σ.Engine7) {t : ℕ} (ht : 2 ^ 10 ≤ t) (J : ℕ) :
    |σ.Z (J + 1) t - σ.Z J t| ≤ σ.E7 J := by
  set k' := σ.k (J + 1) with hk'
  set Q' := σ.k (J + 1) + σ.dmaxB (J + 1) with hQ'
  have hkQ : σ.k J ≤ Q' := hσ.k_le J
  set f : ResidueGroup Q' → ℝ := fun y => ∑ v ∈ σ.blk (J + 1), bT Q' k' v (refDensity k') y -
      refDensity (σ.k J) (residueReduction hkQ y) with hf
  have ht1 : 1 ≤ t := le_trans Nat.one_le_two_pow ht
  have hdiff : σ.Z (J + 1) t - σ.Z J t = ∑ w ∈ σ.fam J,
      (if BValid (t : ℚ) w then (bwt w : ℝ) * f ((bsrc w t).num : ResidueGroup Q') else 0) := by
    unfold Z
    rw [← hk', sum_fam_succ7 hσ, ← sum_sub_distrib]
    refine sum_congr rfl fun w hw => ?_
    have happ : ∀ v, bterm k' (t : ℚ) (w ++ v) =
        if BValid (t : ℚ) w then (bwt w : ℝ) * bterm k' (bsrc w t) v else 0 := fun v => by
      have := bterm_append k' (t : ℤ) w v
      push_cast at this
      exact this
    simp only [happ]
    by_cases hv : BValid (t : ℚ) w
    · simp only [ite_eq_left hv]
      obtain ⟨s, hs⟩ := bvalid_iff_exists_int.1 hv
      have e1 : ∑ v ∈ σ.blk (J + 1), bterm k' (bsrc w t) v =
          ∑ v ∈ σ.blk (J + 1), bT Q' k' v (refDensity k') (s : ResidueGroup Q') := by
        rw [hs]
        exact sum_blk_bterm_eq7 hσ J s
      have e2 : bterm (σ.k J) (t : ℚ) w =
          (bwt w : ℝ) * refDensity (σ.k J) (s : ResidueGroup (σ.k J)) := by
        rw [bterm, ite_eq_left hv, hs, Rat.num_intCast]
      rw [← mul_sum, e1, e2, hs, Rat.num_intCast, hf]
      simp only [residueReduction_intCast]
      ring
    · simp only [ite_eq_right hv, sum_const_zero, bterm, sub_zero]
  have hnn : 0 ≤ residueAvg Q' (fun y => |f y|) := by
    unfold residueAvg
    exact mul_nonneg (by positivity) (sum_nonneg fun y _ => abs_nonneg _)
  have hbound : ∑ w ∈ σ.fam J, (if BValid (t : ℚ) w then
      (bwt w : ℝ) * |f ((bsrc w t).num : ResidueGroup Q')| else 0) ≤
      σ.W J * ((3 / 4 + 2 ^ (-100 : ℤ) + 2 ^ (-40 : ℤ)) * residueAvg Q' (fun y => |f y|)) := by
    rw [← sum_fiberwise_of_maps_to (s := σ.fam J) (t := Icc (σ.dminF J) (σ.dmaxF J))
      (g := ones) (fun w hw => by
        obtain ⟨-, h1, h2, -⟩ := mem_fam7 hσ hw
        exact mem_Icc.2 ⟨h1, h2⟩)]
    calc _ ≤ ∑ d ∈ Icc (σ.dminF J) (σ.dmaxF J),
          (3 / 4 + 2 ^ (-100 : ℤ) + 2 ^ (-40 : ℤ)) * residueAvg Q' (fun y => |f y|) := by
          refine sum_le_sum fun d hd => ?_
          have hcls := class_sum_le (Q := Q') (S := σ.S J) (d := d) ht1
            (A' := 3 / 4 + 2 ^ (-100 : ℤ)) (by positivity) ((σ.fam J).filter (fun w => ones w = d))
            (fun w hw => by
              obtain ⟨hw1, hw2⟩ := mem_filter.1 hw
              obtain ⟨h1, -, -, h4⟩ := mem_fam7 hσ hw1
              exact ⟨h1, hw2, h4⟩) f
          refine hcls.trans (mul_le_mul_of_nonneg_right ?_ hnn)
          have hp : (3 : ℝ) ^ (Q' + d) * 2 ^ 40 ≤ 2 ^ σ.S J := by
            have h1 : (3 : ℕ) ^ (Q' + d) ≤ 3 ^ (σ.k (J + 1) + σ.dmaxB (J + 1) + σ.dmaxF J) :=
              Nat.pow_le_pow_right (by norm_num) (by rw [hQ']; have := (mem_Icc.1 hd).2; omega)
            exact_mod_cast (Nat.mul_le_mul_right _ h1).trans (hσ.pack J)
          have e : (2 : ℝ) ^ (-40 : ℤ) = 1 / 2 ^ 40 := by norm_num
          have hq : (3 : ℝ) ^ (Q' + d) / 2 ^ σ.S J ≤ 2 ^ (-40 : ℤ) := by
            rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
            linarith
          linarith
      _ ≤ _ := by
          rw [sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (by positivity) hnn)
          have : (Icc (σ.dminF J) (σ.dmaxF J)).card ≤ σ.W J := by
            rw [Nat.card_Icc]
            unfold W
            omega
          exact_mod_cast this
  have hL0 : residueAvg Q' (fun y => |f y|) ≤
      mix7 k' + mix7 (σ.k J) + (1 - bmass (σ.blk (J + 1))) :=
    transfer7 hσ.smooth (bPrefixFree_of_length (fun v hv => (mem_blk.1 hv).1)) (hσ.gate (J + 1))
      (fun v hv => by have := (mem_blk.1 hv).2.2; omega) (hσ.gate J) hkQ
  have hbl := one_sub_bmass_blk_le7 hσ (J + 1)
  have hA : (3 / 4 + 2 ^ (-100 : ℤ) + 2 ^ (-40 : ℤ) : ℝ) ≤ 3 / 4 + 2 ^ (-39 : ℤ) := by norm_num
  have hW : (0 : ℝ) ≤ σ.W J := by positivity
  have habs : |∑ w ∈ σ.fam J, (if BValid (t : ℚ) w then
      (bwt w : ℝ) * f ((bsrc w t).num : ResidueGroup Q') else 0)| ≤
      ∑ w ∈ σ.fam J, (if BValid (t : ℚ) w then
      (bwt w : ℝ) * |f ((bsrc w t).num : ResidueGroup Q')| else 0) := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun w _ => ?_)
    split_ifs
    · rw [abs_mul, abs_of_pos (by exact_mod_cast bwt_pos w)]
    · simp
  rw [hdiff]
  refine habs.trans (hbound.trans ?_)
  unfold E7
  calc (σ.W J : ℝ) * ((3 / 4 + 2 ^ (-100 : ℤ) + 2 ^ (-40 : ℤ)) * residueAvg Q' (fun y => |f y|))
      ≤ σ.W J * ((3 / 4 + 2 ^ (-39 : ℤ)) * (mix7 (σ.k J) + mix7 k' +
          2 * Real.exp (-2 * (σ.r (J + 1) : ℝ) ^ 2 / σ.B (J + 1)))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul hA (by linarith) hnn (by positivity)) hW
    _ = _ := by ring

theorem Z_ge7 (hσ : σ.Engine7) {t : ℕ} (ht : 2 ^ 10 ≤ t) (J : ℕ) :
    σ.Z 0 t - ∑ j ∈ range J, σ.E7 j ≤ σ.Z J t := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [sum_range_succ]
    have h := abs_Z_succ_sub_le7 hσ ht J
    have h' := neg_abs_le (σ.Z (J + 1) t - σ.Z J t)
    linarith

theorem Z_zero_eq7 (_hσ : σ.Engine7) (t : ℕ) : σ.Z 0 t = σ.Z0fun (t : ResidueGroup σ.q) := by
  unfold Z Z0fun
  simp only [fam]
  refine sum_congr rfl fun w hw => ?_
  have hw0 : w ∈ σ.blk 0 := (mem_filter.1 hw).1
  have h1 : σ.k 0 + ones w ≤ σ.q := by
    have := (mem_blk.1 hw0).2.2
    unfold q
    omega
  have h := bT_intCast h1 (refDensity (σ.k 0)) (t : ℤ)
  push_cast at h
  rw [h]
  rfl

theorem Z0fun_eq_zero_of_ne7 (_hσ : σ.Engine7) (y : ResidueGroup σ.q) (hq : 8 ≤ σ.q)
    (hy : residueReduction hq y ≠ r6275) : σ.Z0fun y = 0 := by
  unfold Z0fun
  refine sum_eq_zero fun w hw => ?_
  obtain ⟨hw0, -, h8, hpr⟩ := mem_filter.1 hw
  have h1 : σ.k 0 + ones w ≤ σ.q := by
    have := (mem_blk.1 hw0).2.2
    unfold q
    omega
  set n : ℤ := (y.val : ℤ) with hn
  have hyn : y = (n : ResidueGroup σ.q) := by simp [hn]
  rw [hyn, bT_intCast h1]
  split_ifs with hv
  · exfalso
    apply hy
    rw [hyn, residueReduction_intCast, ← hpr, ← dyadicRed_boff_eq_prefixResidue h8]
    obtain ⟨s, hs⟩ := bvalid_iff_exists_int.1 hv
    obtain ⟨m, hm⟩ := boff_mul_two_pow w
    have hX : (2 ^ w.length * n : ℤ) = 3 ^ ones w * s + m := by
      have h := affine_identity w n
      have : (2 ^ w.length * n : ℚ) = 3 ^ ones w * s + m := by
        rw [← hm, ← bwt_mul_two_pow w, ← hs]
        linear_combination (2 : ℚ) ^ w.length * h
      exact_mod_cast this
    rw [dyadicRed_boff 8 w hm]
    have h3 : (3 : ResidueGroup 8) ^ ones w = 0 := by
      rw [← Nat.sub_add_cancel h8, pow_add, three_pow_self_residueGroup, mul_zero]
    have hX8 : (2 : ResidueGroup 8) ^ w.length * (n : ResidueGroup 8) = (m : ResidueGroup 8) := by
      have := congrArg (fun z : ℤ => (z : ResidueGroup 8)) hX
      push_cast at this
      rw [this, h3, zero_mul, zero_add]
    have h2 := two_pow_mul_inv_two_pow 8 w.length
    linear_combination (-(n : ResidueGroup 8)) * h2 + 2⁻¹ ^ w.length * hX8
  · rfl

theorem residueAvg_Z0fun7 (_hσ : σ.Engine7) : residueAvg σ.q σ.Z0fun = bmass σ.F0 := by
  unfold Z0fun
  rw [residueAvg_sum, bmass]
  refine sum_congr rfl fun w hw => ?_
  have hw0 : w ∈ σ.blk 0 := (mem_filter.1 hw).1
  have h1 : σ.k 0 + ones w ≤ σ.q := by
    have := (mem_blk.1 hw0).2.2
    unfold q
    omega
  rw [residueAvg_bT h1, residueAvg_refDensity, mul_one]

theorem bmass_F0_ge7 (hσ : σ.Engine7) :
    (617014680840434 / 2 ^ 62 : ℝ) - 2 * Real.exp (-16) ≤ bmass σ.F0 := by
  have hD8 : 8 ≤ σ.B 0 := by
    have h := hσ.dmin0
    have : σ.dminB 0 ≤ σ.B 0 := by simp only [dminB, winLo]; omega
    omega
  set A : Finset BWord := (allWords (σ.B 0)).filter (fun v => boff v ≤ 3 / 4 ∧
      (8 ≤ ones v → prefixResidue 8 (bgeom v) = r6275)) with hA
  have hAlen : ∀ v ∈ A, v.length = σ.B 0 := fun v hv => mem_allWords.1 (mem_filter.1 hv).1
  -- the joint law is below the mass of the truncated expansions
  have hsub : {u : Word | u.length = σ.B 0 ∧
      (off u : ℝ) ≤ ((offlawGrid ((384 : Fin 6199) : ℕ) : ℚ) : ℝ) ∧ prefixResidue 8 u = r6275} ⊆
      {u : Word | u.length = σ.B 0 ∧ (bexp u).take (σ.B 0) ∈ A} := by
    rintro u ⟨hu1, hu2, hu3⟩
    refine ⟨hu1, ?_⟩
    obtain ⟨m, hm⟩ := bgeom_take_bexp u (σ.B 0)
    have hlen : ((bexp u).take (σ.B 0)).length = σ.B 0 := by
      rw [List.length_take, min_eq_left (hu1 ▸ length_le_length_bexp u)]
    refine mem_filter.2 ⟨mem_allWords.2 hlen, ?_, fun h8 => ?_⟩
    · have e : offlawGrid ((384 : Fin 6199) : ℕ) = 3 / 4 := offlawGrid_384
      rw [e] at hu2
      have hq : off u ≤ 3 / 4 := by exact_mod_cast hu2
      rw [boff_eq_off_bgeom, hm]
      exact (off_take_le u m).trans hq
    · have h1 : (u.take m).length = ones ((bexp u).take (σ.B 0)) := by rw [← hm, length_bgeom]
      rw [List.length_take] at h1
      have hm8 : 8 ≤ m := by omega
      rw [hm, ← hu3]
      simp only [prefixResidue_def, List.take_take, min_eq_left hm8]
  obtain ⟨g, Y, hg, hY, hY8⟩ := exists_isOfflawCert_isJointCert
  have hJ := hY.div_le_jointLaw hg (q := 8) (D := σ.B 0) (by norm_num) le_rfl hD8 384 r6275
  have hE : ((617014680840434 : ℕ) : ENNReal) / 2 ^ 62 ≤ (A.card : ENNReal) / 2 ^ σ.B 0 := by
    calc ((617014680840434 : ℕ) : ENNReal) / 2 ^ 62 ≤ (Y 8 r6275 384 : ENNReal) / 2 ^ 62 := by
          gcongr
          exact_mod_cast hY8
      _ ≤ _ := hJ
      _ ≤ _ := by rw [jointLaw_def]; exact geomMass_mono hsub
      _ = _ := card_trunc_eq_geomMass (σ.B 0) A hAlen
  have hR : (617014680840434 / 2 ^ 62 : ℝ) ≤ A.card / 2 ^ σ.B 0 := by
    have h := ENNReal.toReal_mono (ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (by simp)) hE
    simp only [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_pow,
      ENNReal.toReal_ofNat] at h
    exact_mod_cast h
  have hbA : bmass A = A.card / 2 ^ σ.B 0 := by
    rw [bmass, sum_congr rfl (fun v hv => by rw [hAlen v hv]), sum_const, nsmul_eq_mul,
      div_eq_mul_inv]
  have hblk_sub : σ.blk 0 ⊆ allWords (σ.B 0) := filter_subset _ _
  have hcompl : bmass (allWords (σ.B 0) \ σ.blk 0) = 1 - bmass (σ.blk 0) := by
    have h := sum_sdiff (f := fun v : BWord => ((2 : ℝ) ^ v.length)⁻¹) hblk_sub
    have h1 : bmass (allWords (σ.B 0)) = 1 := by
      rw [bmass, sum_congr rfl (fun v hv => by rw [mem_allWords.1 hv]), sum_const, card_allWords,
        nsmul_eq_mul]
      push_cast
      field_simp
    unfold bmass at h1 ⊢
    linarith
  have hsplit : bmass A ≤ bmass σ.F0 + bmass (allWords (σ.B 0) \ σ.blk 0) := by
    unfold bmass
    rw [← sum_filter_add_sum_filter_not A (fun v => v ∈ σ.blk 0)]
    refine add_le_add (sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity)
      (sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity)
    · intro v hv
      obtain ⟨hvA, hvb⟩ := mem_filter.1 hv
      obtain ⟨-, hoff, hpr⟩ := mem_filter.1 hvA
      have h8 : 8 ≤ ones v := le_trans hσ.dmin0 (mem_blk.1 hvb).2.1
      exact mem_filter.2 ⟨hvb, hoff, h8, hpr h8⟩
    · intro v hv
      obtain ⟨hvA, hvb⟩ := mem_filter.1 hv
      exact mem_sdiff.2 ⟨(mem_filter.1 hvA).1, hvb⟩
  have hexp : Real.exp (-2 * (σ.r 0 : ℝ) ^ 2 / σ.B 0) ≤ Real.exp (-16) := by
    apply Real.exp_le_exp.2
    have hB : (0 : ℝ) < σ.B 0 := by exact_mod_cast hσ.B_pos 0
    have h8 : 8 * (σ.B 0 : ℝ) ≤ (σ.r 0 : ℝ) ^ 2 := by exact_mod_cast hσ.r0_sq
    rw [div_le_iff₀ hB]
    nlinarith
  have hH := one_sub_bmass_blk_le7 hσ 0
  linarith

theorem eight_le_q7 (hσ : σ.Engine7) : 8 ≤ σ.q := by
  have h := hσ.dmin0
  have hr : 1 ≤ σ.r 0 := by
    rcases Nat.eq_zero_or_pos (σ.r 0) with h0 | h0
    · have h8 := hσ.r0_sq
      have hB := hσ.B_pos 0
      rw [h0] at h8
      omega
    · exact h0
  have h1 : σ.dminB 0 ≤ σ.dmaxB 0 := by
    simp only [dminB, dmaxB, winLo, winHi]
    omega
  unfold q
  omega

theorem exists_Z0fun_ge7 (hσ : σ.Engine7) :
    ∃ y : ResidueGroup σ.q, (8763 / 10000 : ℝ) ≤ σ.Z0fun y := by
  obtain ⟨y, hy⟩ := exists_ge_of_supported (eight_le_q7 hσ) σ.Z0fun r6275
    (fun y hy => Z0fun_eq_zero_of_ne7 hσ y (eight_le_q7 hσ) hy)
  refine ⟨y, le_trans ?_ hy⟩
  rw [residueAvg_Z0fun7 hσ]
  have h1 := bmass_F0_ge7 hσ
  have h2 := mean_numeric
  nlinarith

end CollatzPosDens.Level.FixedTime.Sched
end
