module

public import Level.Six.Row
public import Level.Six.Potential

/-!
# The first prefix family at two total precisions

The clipping inequality uses only the initial window. In the transfer
for each word the number of remaining digits depends on its odd count.
Both transfers have mean equal to the same binary mass.
-/

@[expose] public section
open Finset
namespace CollatzPosDens.Level.FixedTime.Sched

variable {σ : Sched} {q L : ℕ}

/-- Initial clipping from the joint certificate, as in
`Level.FixedTime.Propagation`, using only generation zero. -/
private theorem first_clipping (hd : 8 ≤ σ.dminB 0) (hb : 1 ≤ σ.B 0)
    (hr : 2 * σ.r 0 ≤ σ.B 0) (hr₂ : 8 * σ.B 0 ≤ σ.r 0 ^ 2) :
    (617014680840434 / 2 ^ 62 : ℝ) - 2 * Real.exp (-16) ≤ bmass σ.F0 := by
  have hD8 : 8 ≤ σ.B 0 := by
    have h := hd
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
      have h8 : 8 ≤ ones v := le_trans hd (mem_blk.1 hvb).2.1
      exact mem_filter.2 ⟨hvb, hoff, h8, hpr h8⟩
    · intro v hv
      obtain ⟨hvA, hvb⟩ := mem_filter.1 hv
      exact mem_sdiff.2 ⟨(mem_filter.1 hvA).1, hvb⟩
  have hexp : Real.exp (-2 * (σ.r 0 : ℝ) ^ 2 / σ.B 0) ≤ Real.exp (-16) := by
    apply Real.exp_le_exp.2
    have hB : (0 : ℝ) < σ.B 0 := by exact_mod_cast hb
    have h8 : 8 * (σ.B 0 : ℝ) ≤ (σ.r 0 : ℝ) ^ 2 := by exact_mod_cast hr₂
    rw [div_le_iff₀ hB]
    nlinarith
  have hH : 1 - bmass (σ.blk 0) ≤
      2 * Real.exp (-2 * (σ.r 0 : ℝ) ^ 2 / σ.B 0) :=
    one_sub_bmass_window_le hb hr
  linarith

theorem first_mean6 : (8763 / 10000 : ℝ) ≤ 3 ^ 8 * bmass row6.F0 := by
  exact mean_numeric.trans (mul_le_mul_of_nonneg_left
    (first_clipping Row6.dmin0 (Row6.B_pos 0) (Row6.rad 0) Row6.r0_sq) (by positivity))

/-- Lift the prefix mass at total precision `L` to precision `q`. -/
noncomputable def firstMass6 (σ : Sched) (q L : ℕ) (y : ResidueGroup q) : ℝ :=
  ∑ w ∈ σ.F0, bT q (L - ones w) w (refDensity (L - ones w)) y

private theorem remaining_digits6 (hl : σ.dmaxF 0 ≤ L) (hq : L ≤ q)
    {w : BWord} (hw : w ∈ σ.F0) : L - ones w + ones w ≤ q := by
  have hb : w ∈ σ.blk 0 := (mem_filter.mp hw).1
  have hd : ones w ≤ σ.dmaxF 0 := by simpa [dmaxF] using (mem_blk.mp hb).2.2
  rwa [Nat.sub_add_cancel (hd.trans hl)]

theorem firstMass6_natCast (hl : σ.dmaxF 0 ≤ L) (hq : L ≤ q) (t : ℕ) :
    σ.firstMass6 q L (t : ResidueGroup q) = σ.varMass 0 L t := by
  simp only [firstMass6, varMass, fam]
  refine sum_congr rfl fun w hw => ?_
  have h := bT_intCast (remaining_digits6 hl hq hw) (refDensity (L - ones w)) (t : ℤ)
  push_cast at h
  exact h

theorem firstMass6_mean (hl : σ.dmaxF 0 ≤ L) (hq : L ≤ q) :
    residueAvg q (σ.firstMass6 q L) = bmass σ.F0 := by
  unfold firstMass6
  rw [residueAvg_sum, bmass]
  refine sum_congr rfl fun w hw => ?_
  rw [residueAvg_bT (remaining_digits6 hl hq hw), residueAvg_refDensity, mul_one]

theorem firstMass6_nonneg (y : ResidueGroup q) : 0 ≤ σ.firstMass6 q L y := by
  refine sum_nonneg fun w _ => ?_
  exact bT_nonneg (fun z => refDensity_nonneg _ z) y

/-- Every valid prefix forces the same low eight ternary digits. -/
theorem firstMass6_support (hl : σ.dmaxF 0 ≤ L) (hq : L ≤ q) (h8q : 8 ≤ q)
    (y : ResidueGroup q) (hy : residueReduction h8q y ≠ r6275) : σ.firstMass6 q L y = 0 := by
  unfold firstMass6
  refine sum_eq_zero fun w hw => ?_
  have h1 := remaining_digits6 hl hq hw
  obtain ⟨-, -, h8, hpr⟩ := mem_filter.1 hw
  set n : ℤ := (y.val : ℤ) with hn
  have hyn : y = (n : ResidueGroup q) := by simp [hn]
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

/-- Use a positive representative so the zero class is covered by the
same histogram estimate as every other class. -/
theorem firstMass6_upper (hσ : σ.Engine6) (hl : σ.dmaxF 0 ≤ q)
    (hp : 3 ^ q * 2 ^ 40 ≤ 2 ^ σ.S 0) (y : ResidueGroup q) :
    σ.firstMass6 q q y ≤ (3 / 4 + 2 ^ (-39 : ℤ)) * σ.W 0 := by
  let t := y.val + 3^q
  have ht : 1 ≤ t := by change 0 < y.val + 3 ^ q; positivity
  have hy : (t : ResidueGroup q) = y := by
    unfold t
    rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_self, add_zero]
  rw [← hy, firstMass6_natCast hl le_rfl]
  have hc := pack6 hσ ht 0 (fun d => q - d) (fun d => refDensity (q - d))
    (B := 1) (by norm_num) (fun d _ hd => by
      rw [Nat.sub_add_cancel (hd.trans hl)]
      exact hp) (fun d _ _ => by
        simp only [abs_of_nonneg (refDensity_nonneg _ _), residueAvg_refDensity, le_refl])
  simpa only [varMass, bterm, abs_of_nonneg (refDensity_nonneg _ _), mul_one] using hc

end CollatzPosDens.Level.FixedTime.Sched
end
