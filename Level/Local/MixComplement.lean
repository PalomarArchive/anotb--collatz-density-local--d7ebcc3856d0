/-
Parts adapted from CollatzPosDens.Mixing, Copyright (c) 2026 Axiom Math.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Level.Local.Data
public import Level.Local.MixWindow
public import CollatzPosDens.Mixing.MxShComplement
public import CollatzPosDens.Mixing.MxOscPerturb
public import CollatzPosDens.Mixing.MxSubmassLe
public import CollatzPosDens.Mixing.MxSubmassTotal
public import CollatzPosDens.Mixing.MxSubmassUnion

/-!
# Cost of discarding words outside the window

Adapt the two concentration probes, offset tail and perturbation estimates
of MxShProbeTail, MxShComplement and MxShJoint to the lower gate.
-/

@[expose] public section

open scoped ENNReal

namespace CollatzPosDens.F7Mix

/-- The exponent estimate behind the tail bound: for `n ≥ 2^54`, `1 ≤ t ≤ n` and `v = 2 h^sh_n`,
`16 log n ≤ min (v²/(32t)) (v/8)`. -/
private lemma probe_exponent {n t : ℕ}
    (hn : 2 ^ 54 ≤ n) (ht : 1 ≤ t) (htn : t ≤ n) :
    16 * Real.log n ≤ min ((2 * (shWidth n : ℝ)) ^ 2 / (32 * t)) (2 * (shWidth n : ℝ) / 8) := by
  have hn' : ((2 : ℝ) ^ 54) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith [show (0 : ℝ) < 2 ^ 54 by positivity]
  have ht0 : (0 : ℝ) < t := by exact_mod_cast ht
  have htn' : (t : ℝ) ≤ n := by exact_mod_cast htn
  set L := Real.log n with hL
  have hL0 : 0 ≤ L := Real.log_natCast_nonneg n
  set h := (shWidth n : ℝ) with hh
  have hh0 : 0 ≤ h := Nat.cast_nonneg _
  -- `h² ≥ 128 n L`
  have hsq : 128 * n * L ≤ h ^ 2 := by
    have h1 := sqrt_le_shWidth n
    have h2 : (0 : ℝ) ≤ 128 * n * L := by positivity
    calc 128 * n * L = Real.sqrt (128 * n * L) ^ 2 := (Real.sq_sqrt h2).symm
      _ ≤ h ^ 2 := by gcongr
  -- `32 L ≤ n`
  have hLs : L ≤ Real.sqrt n := log_le_sqrt hn0.le
  have hs32 : 32 ≤ Real.sqrt n := by
    rw [Real.le_sqrt (by norm_num) hn0.le]
    linarith [show (32 : ℝ) ^ 2 ≤ 2 ^ 54 by norm_num]
  have h32 : 32 * L ≤ n := by
    have := Real.mul_self_sqrt hn0.le
    nlinarith [Real.sqrt_nonneg (n : ℝ)]
  -- `h ≥ 64 L`
  have h64 : 64 * L ≤ h := by
    have : (64 * L) ^ 2 ≤ h ^ 2 := by nlinarith
    exact (pow_le_pow_iff_left₀ (by positivity) hh0 two_ne_zero).1 this
  refine le_min ?_ (by linarith)
  rw [le_div_iff₀ (by positivity)]
  have : 16 * L * (32 * t) ≤ 16 * L * (32 * n) := by gcongr
  nlinarith

/-- **Degree deviations at a fixed index.** For `n ≥ 2^54` and `t ≤ n`,
`𝐩({w ∈ ℤ_{≥1}^n : |A(w_{≤t}) - 2t| ≥ 2 h^sh_n}) ≤ 2 n^{-16}`. -/
theorem probe {n t : ℕ} (hn : 2 ^ 54 ≤ n)
    (htn : t ≤ n) :
    geomMass {w : Word | w.length = n ∧
        2 * (shWidth n : ℝ) ≤ |(Word.valSum (w.take t) : ℝ) - 2 * t|} ≤
      ENNReal.ofReal (2 * (n : ℝ) ^ (-16 : ℝ)) := by
  have hn0 : (0 : ℝ) < n := by
    have : 0 < n := lt_of_lt_of_le (by positivity) hn
    exact_mod_cast this
  set v := 2 * (shWidth n : ℝ) with hv
  have hv0 : 0 < v := by
    have := shWidth_pos (n := n) (le_trans (by norm_num) hn)
    have : (0 : ℝ) < shWidth n := by exact_mod_cast this
    positivity
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · refine (geomMass_mono (V := ∅) ?_).trans (by simp)
    rintro w ⟨-, h⟩
    simp at h
    linarith
  have hset : {w : Word | w.length = n ∧ v ≤ |(Word.valSum (w.take t) : ℝ) - 2 * t|} =
      {w : Word | w.length = n ∧ (w.drop 0).take t ∈
        {u : Word | u.length = t ∧ v ≤ |(u.valSum : ℝ) - 2 * t|}} := by
    ext w
    simp only [Set.mem_ofPred_eq, List.drop_zero]
    exact ⟨fun ⟨hw, h⟩ => ⟨hw, by simp [hw, htn], h⟩, fun ⟨hw, _, h⟩ => ⟨hw, h⟩⟩
  rw [hset, geomMass_setOf_block_mem (by omega) (fun u hu => hu.1)]
  refine (geomMass_abs_valSum_sub_ge_le t v hv0.le).trans (ENNReal.ofReal_le_ofReal ?_)
  have hexp := probe_exponent hn ht htn
  rw [← hv] at hexp
  have : Real.exp (-min (v ^ 2 / (32 * t)) (v / 8)) ≤ (n : ℝ) ^ (-16 : ℝ) := by
    rw [Real.rpow_def_of_pos hn0]
    exact Real.exp_le_exp.2 (by linarith)
  linarith

/-- `n^2 ≤ 2^{J^{sh}_n}` for `n ≥ 1`. -/
private lemma sq_le_two_pow_shJ {n : ℕ} (hn : 1 ≤ n) : (n : ℝ) ^ 2 ≤ 2 ^ shJ n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hJ := le_shJ n
  calc (n : ℝ) ^ 2 = (2 : ℝ) ^ (2 * Real.logb 2 n) := by
        rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hn0]
        norm_cast
    _ ≤ (2 : ℝ) ^ (shJ n : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hJ
    _ = 2 ^ shJ n := Real.rpow_natCast _ _

/-- **Mass outside the retained words.** For every integer `n ≥ n₀ = 2^54`,
`𝐩(ℤ_{≥1}^n \ R^{sh}_n) ≤ 7 n^{-2} + 4 n^{-16}`. -/
theorem complement {n : ℕ} (hn : 2 ^ 54 ≤ n) :
    geomMass {w : Word | w.length = n ∧ w ∉ shRetained n} ≤
      ENNReal.ofReal (7 * (n : ℝ) ^ (-2 : ℝ) + 4 * (n : ℝ) ^ (-16 : ℝ)) := by
  have hlo := low hn
  have hhi := high hn
  set H := shHeight n with hH
  set h := shWidth n with hh
  set J := shJ n with hJ
  set kl := (shKLo n).toNat with hkl
  set kh := (shKHi n).toNat with hkh
  have hkleq := shKLo_eq n
  have hkheq := shKHi_eq n
  rw [← hH, ← hh] at hkleq hkheq
  have hkl1 : 1 ≤ kl := by omega
  have hkhle : kh ≤ n := by omega
  have hklH : 2 * kl + 2 * h ≤ H := by omega
  have hkhH : H + 2 * h ≤ 2 * kh := by omega
  have hkl_lo : shKLo n = (kl : ℤ) := by omega
  have hkh_hi : shKHi n = (kh : ℤ) := by omega
  set E₁ : Set Word := {w : Word | w.length = n ∧
    2 * (shWidth n : ℝ) ≤ |(Word.valSum (w.take kl) : ℝ) - 2 * kl|} with hE₁
  set E₂ : Set Word := {w : Word | w.length = n ∧
    2 * (shWidth n : ℝ) ≤ |(Word.valSum (w.take kh) : ℝ) - 2 * kh|} with hE₂
  set E₃ : Set Word := {w : Word | w.length = n ∧ (2 : ℝ) ^ J ≤ (off w : ℝ)} with hE₃
  have hsub : {w : Word | w.length = n ∧ w ∉ shRetained n} ⊆ E₁ ∪ E₂ ∪ E₃ := by
    rintro w ⟨hw, hnot⟩
    by_contra hc
    simp only [Set.mem_union, not_or] at hc
    obtain ⟨⟨h₁, h₂⟩, h₃⟩ := hc
    apply hnot
    set S : ℕ → ℕ := fun i => Word.valSum (w.take i) with hS
    have hS₁ : S kl < H := by
      have : ¬ (2 * (h : ℝ) ≤ |(S kl : ℝ) - 2 * kl|) := fun h' => h₁ ⟨hw, h'⟩
      rw [not_le, abs_lt] at this
      have : (S kl : ℝ) < H := by
        have : ((2 * kl + 2 * h : ℕ) : ℝ) ≤ H := by exact_mod_cast hklH
        push_cast at this
        linarith
      exact_mod_cast this
    have hS₂ : H ≤ S kh := by
      have : ¬ (2 * (h : ℝ) ≤ |(S kh : ℝ) - 2 * kh|) := fun h' => h₂ ⟨hw, h'⟩
      rw [not_le, abs_lt] at this
      have : (H : ℝ) ≤ S kh := by
        have : ((H + 2 * h : ℕ) : ℝ) ≤ ((2 * kh : ℕ) : ℝ) := by exact_mod_cast hkhH
        push_cast at this
        linarith
      exact_mod_cast this
    have hmem : S kh ∈ Word.partialSums w :=
      Word.mem_partialSums.2 ⟨kh, by omega, by omega, rfl⟩
    obtain ⟨u, a, r, hwe, hu, ha⟩ :=
      Word.exists_eq_append_cons_of_lt_mem_partialSums (N := H - 1) hmem (by omega)
    have hcard : Finset.card (Word.exposedPattern (H - 1) w) = u.length := by
      rw [hwe]
      exact Word.card_exposedPattern_append_cons r hu ha
    have hDkh : u.length < kh := by
      by_contra hc
      have htk : w.take kh = u.take kh := by
        rw [hwe, List.take_append_of_le_length (by omega)]
      have : S kh ≤ Word.valSum u := by
        simp only [hS, htk]
        exact Word.valSum_le_of_isPrefix (List.take_prefix _ _)
      omega
    have hDkl : kl ≤ u.length := by
      by_contra hc
      have htk : w.take (u.length + 1) = u ++ [a] := by
        rw [hwe, List.take_append, List.take_of_length_le (by omega)]
        simp
      have hle : S (u.length + 1) ≤ S kl :=
        Word.valSum_le_of_isPrefix (List.take_prefix_take_left (by omega))
      have : S (u.length + 1) = Word.valSum u + a := by
        simp only [hS, htk, Word.valSum_append, Word.valSum_singleton]
      omega
    have hlen : Finset.card (Word.exposedPattern (H - 1) w) < w.length := by omega
    have hoff := Word.off_eq_setOffset_exposedPattern_add hlen
    have hx0 : 0 ≤ ((setOffset (Word.exposedPattern (H - 1) w) : ℚ) : ℝ) := by
      exact_mod_cast setOffset_nonneg _
    have hxJ : ((setOffset (Word.exposedPattern (H - 1) w) : ℚ) : ℝ) < 2 ^ J := by
      have h3 : ¬ ((2 : ℝ) ^ J ≤ (off w : ℝ)) := fun h' => h₃ ⟨hw, h'⟩
      have hle : setOffset (Word.exposedPattern (H - 1) w) ≤ off w := by
        rw [hoff]
        have := off_nonneg (Word.fresh (H - 1) w)
        have : (0 : ℚ) ≤ (3 : ℚ) ^ Finset.card (Word.exposedPattern (H - 1) w) *
            ((2 : ℚ) ^ (H - 1))⁻¹ * off (Word.fresh (H - 1) w) := by positivity
        linarith
      have : ((setOffset (Word.exposedPattern (H - 1) w) : ℚ) : ℝ) ≤ (off w : ℝ) := by
        exact_mod_cast hle
      linarith [not_le.1 h3]
    obtain ⟨j, hj⟩ := exists_mem_mxShShell hx0
    have hjJ : j ≤ J := by
      by_contra hc
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      have h1 := le_of_mem_mxShShell_succ hj
      have h2 : (2 : ℝ) ^ J ≤ 2 ^ j' := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    refine mxShSlice_subset_shRetained (d := u.length) (j := j) (by omega) (by omega)
      (by omega) hjJ ⟨hw, ?_⟩
    exact mem_shRetainedHeads.2 ⟨Word.exposedPattern_subset_Icc _ _, hcard, hj⟩
  have hn0 : (0 : ℝ) < n := by
    have : 0 < n := by omega
    exact_mod_cast this
  have hm₁ : geomMass E₁ ≤ ENNReal.ofReal (2 * (n : ℝ) ^ (-16 : ℝ)) :=
    probe hn (by omega)
  have hm₂ : geomMass E₂ ≤ ENNReal.ofReal (2 * (n : ℝ) ^ (-16 : ℝ)) :=
    probe hn hkhle
  have hm₃ : geomMass E₃ ≤ ENNReal.ofReal (7 * (n : ℝ) ^ (-2 : ℝ)) := by
    refine (geomMass_offsetTail_le n (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_)
    have hsq := sq_le_two_pow_shJ (n := n) (by omega)
    rw [Real.rpow_neg hn0.le, ← div_eq_mul_inv, show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
    push_cast
    gcongr
    linarith
  calc geomMass {w : Word | w.length = n ∧ w ∉ shRetained n}
      ≤ geomMass (E₁ ∪ E₂ ∪ E₃) := geomMass_mono hsub
    _ ≤ geomMass E₁ + geomMass E₂ + geomMass E₃ := by
        refine (geomMass_union_le _ _).trans ?_
        gcongr
        exact geomMass_union_le _ _
    _ ≤ ENNReal.ofReal (2 * (n : ℝ) ^ (-16 : ℝ)) + ENNReal.ofReal (2 * (n : ℝ) ^ (-16 : ℝ)) +
          ENNReal.ofReal (7 * (n : ℝ) ^ (-2 : ℝ)) := by gcongr
    _ = ENNReal.ofReal (7 * (n : ℝ) ^ (-2 : ℝ) + 4 * (n : ℝ) ^ (-16 : ℝ)) := by
        have a : 0 ≤ 2 * (n : ℝ) ^ (-16 : ℝ) := by positivity
        have b : 0 ≤ 7 * (n : ℝ) ^ (-2 : ℝ) := by positivity
        rw [← ENNReal.ofReal_add a a, ← ENNReal.ofReal_add (by positivity) b]
        congr 1
        ring

/-- The mass outside the retained words controls the distance between `μ_n` and the submass
of the retained words: `∑_y |μ_n(y) - Sub^n_R(y)| ≤ 7 n^{-2} + 4 n^{-16}`. -/
private theorem complement_distance {n : ℕ} (hn : 2 ^ 54 ≤ n) :
    ∑ y, |(refLaw n y).toReal - (subMass n (shRetained n) y).toReal| ≤
      7 * (n : ℝ) ^ (-2 : ℝ) + 4 * (n : ℝ) ^ (-16 : ℝ) := by
  set C : Set Word := {w : Word | w.length = n ∧ w ∉ shRetained n} with hC
  have hRlen : shRetained n ⊆ {w : Word | w.length = n} := fun _ hw => length_of_mem_shRetained hw
  have hClen : C ⊆ {w : Word | w.length = n} := fun _ hw => hw.1
  have hdisj : Disjoint (shRetained n) C := Set.disjoint_left.2 fun _ hR hC => hC.2 hR
  have hunion : {w : Word | w.length = n} = shRetained n ∪ C := by
    ext w
    simp only [Set.mem_union, Set.mem_ofPred_eq, hC]
    constructor
    · intro hw
      by_cases hR : w ∈ shRetained n
      · exact Or.inl hR
      · exact Or.inr ⟨hw, hR⟩
    · rintro (hR | hw)
      · exact length_of_mem_shRetained hR
      · exact hw.1
  have hy : ∀ y, |(refLaw n y).toReal - (subMass n (shRetained n) y).toReal| =
      (subMass n C y).toReal := by
    intro y
    rw [← subMass_length_eq_refLaw, hunion, subMass_union n hdisj,
      ENNReal.toReal_add (subMass_ne_top_of_subset_length n hRlen y)
        (subMass_ne_top_of_subset_length n hClen y), add_sub_cancel_left,
      abs_of_nonneg ENNReal.toReal_nonneg]
  simp_rw [hy]
  rw [← ENNReal.toReal_sum fun y _ => subMass_ne_top_of_subset_length n hClen y, sum_subMass]
  have hb := complement hn
  rw [← hC] at hb
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hb).trans
    (ENNReal.toReal_ofReal (by positivity)).le

/-- The oscillation cost of discarding the complement is at most 15/n². -/
theorem perturb {n m : ℕ} (hn : 2 ^ 54 ≤ n) (hmn : m ≤ n) :
    oscillation hmn (fun y => (refLaw n y).toReal) ≤
      oscillation hmn (fun y => (subMass n (shRetained n) y).toReal) +
        15 / (n : ℝ) ^ 2 := by
  have hdef := complement_distance hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn8 : (8 : ℝ) ≤ n := by exact_mod_cast (show 8 ≤ n by omega)
  have h16 : 8 * (n : ℝ) ^ (-16 : ℝ) ≤ (n : ℝ) ^ (-2 : ℝ) := by
    have hsplit : (n : ℝ) ^ (-16 : ℝ) = (n : ℝ) ^ (-2 : ℝ) * ((n : ℝ) ^ (14 : ℕ))⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_neg hnpos.le, ← Real.rpow_add hnpos]
      norm_num
    have h14 : (8 : ℝ) ≤ (n : ℝ) ^ (14 : ℕ) :=
      hn8.trans (le_self_pow₀ (by linarith) (by norm_num))
    have hinv : ((n : ℝ) ^ (14 : ℕ))⁻¹ ≤ 1 / 8 := by
      rw [inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) h14
    have h2 : 0 ≤ (n : ℝ) ^ (-2 : ℝ) := by positivity
    rw [hsplit]
    nlinarith
  calc oscillation hmn (fun y => (refLaw n y).toReal)
      ≤ oscillation hmn (fun y => (subMass n (shRetained n) y).toReal) +
          2 * ∑ y, |(refLaw n y).toReal - (subMass n (shRetained n) y).toReal| :=
        oscillation_le_add_two_mul_sum_abs_sub hmn _ _
    _ ≤ oscillation hmn (fun y => (subMass n (shRetained n) y).toReal) +
          15 * (n : ℝ) ^ (-2 : ℝ) := by linarith
    _ = _ := by rw [Real.rpow_neg hnpos.le, Real.rpow_two, div_eq_mul_inv]

end CollatzPosDens.F7Mix
end
