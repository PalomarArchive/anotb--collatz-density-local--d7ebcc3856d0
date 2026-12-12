module

public import Level.Six.DoubleCut
public import Level.Six.SignPacket
public import Level.Six.SignCost
public import Level.Six.PairTail
public import Level.Six.MixedPair
public import Level.Dyadic.Center

/-!
# Cancellation at the bit following the skip

At a centered frequency 2^u a with a odd, the bit numbered u+1
contributes a sign. For a long skip, group a suffix ending at this
bit by its number of ones. For a short skip, use a two-bit estimate.
-/

@[expose] public section
namespace CollatzLocal.Binary

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime

private theorem close_short {s k : ℕ} {a : ResidueGroup s} (ha : IsUnit a)
    (hk : k < 256) (hp : Crest s ‖refLawDft s (2 ^ k * a)‖) {c : ℝ}
    (hc : 0 ≤ c)
    (hcost : c ^ 2 * (1 + ((k : ℝ) + 2) / 2048) ^ 5 < 1)
    (hsum : (∑ w ∈ allWords k, totalWeight s 2 (3 ^ ones w * a)) ≤ c * ((2 : ℝ) ^ k * 2 ^ 2)) :
    False := by
  apply no_discount ha hp 2 (d := 0) hsum
  · have ht : ∀ w ∈ allWords k, ∀ j ∈ range 3, overrun s 2 (ones w) j = 0 := by
      intro w hw j hj
      have h₁ := (ones_le_length w).trans_eq (mem_allWords.mp hw)
      have h₂ := mem_range.mp hj
      have h₃ := hp.big
      exact ite_eq_right (by omega)
    rw [sum_eq_zero (fun w hw => sum_eq_zero (ht w hw)), zero_mul, zero_mul]
  · rw [add_zero]
    have hf := factor_nn (k + 2)
    apply (sq_lt_sq₀ (mul_nonneg hc hf) (by norm_num : (0 : ℝ) ≤ 1)).mp
    rw [mul_pow, factor_sq, one_pow, Nat.cast_add, Nat.cast_ofNat]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (min_le_right _ _) 5) (sq_nonneg _)) hcost

private theorem short_crest {s u : ℕ} {a : ℤ} (ha : Odd a)
    (hb : 2 ^ (u + 1) * |a| ≤ (3 : ℤ) ^ s) (hi : IsUnit (a : ResidueGroup s))
    (hu : u < 256) (hp : Crest s ‖refLawDft s (2 ^ u * (a : ResidueGroup s))‖) :
    False := by
  cases u with
  | zero =>
    exact close_short hi hu hp (by norm_num) (by norm_num) (short_discount ha hb)
  | succ k =>
    rw [pow_succ, mul_assoc] at hp
    apply close_short ((isUnit_two_residueGroup s).mul hi) (by omega) hp
      (by norm_num) _ (pair_sign ha hb)
    have hk : (k : ℝ) + 2 ≤ 256 := by
      exact_mod_cast (show k + 2 ≤ 256 by omega)
    apply lt_of_le_of_lt _ (by norm_num : (0.7 : ℝ) ^ 2 * (1 + 256 / 2048) ^ 5 < 1)
    gcongr

private theorem long_crest {s u : ℕ} {a : ℤ} (ha : Odd a)
    (hb : 2 ^ (u + 1) * |a| ≤ (3 : ℤ) ^ s) (hi : IsUnit (a : ResidueGroup s))
    (hu : 256 ≤ u) (hp : Crest s ‖refLawDft s (2 ^ u * (a : ResidueGroup s))‖) :
    False := by
  obtain ⟨k, m, he, hm, hc⟩ := sign_cost (show 256 ≤ u + 1 by omega)
  have hl := sign_length ha hb
  rw [he] at hb hl hc
  have hp' : Crest s ‖refLawDft s (2 ^ k * (2 ^ (m - 1) * (a : ResidueGroup s)))‖ := by
    rw [← mul_assoc, ← pow_add, show k + (m - 1) = u by omega]
    exact hp
  have hi' := ((isUnit_two_residueGroup s).pow (m - 1)).mul hi
  have ht := pair_tail (k := k) (m := m) hp.big (by omega) hl
  refine no_discount hi' hp' m (sign_packet hm ha hb) (d := 0.02) ht ?_
  let c := 1 / Real.sqrt m + 2 * Real.sqrt m * (0.966 : ℝ) ^ k
  have h : c * factor (k + m) ≤ 0.97 := by
    have hc₀ : 0 ≤ c := by unfold c; positivity
    apply (sq_le_sq₀ (mul_nonneg hc₀ (factor_nn _)) (by norm_num)).mp
    rw [mul_pow, factor_sq]
    exact hc
  exact (add_le_add_left h _).trans_lt (by norm_num)

private theorem no_crest {s : ℕ} {x : ResidueGroup s} (hx : IsUnit x)
    (hp : Crest s ‖refLawDft s x‖) : False := by
  have := hp.big
  obtain ⟨u, a, ha, hb, -, hi, he⟩ := center (by omega) x hx
  rw [he] at hp
  rcases lt_or_ge u 256 with hu|hu
  · exact short_crest ha hb hi hu hp
  · exact long_crest ha hb hi hu hp

/-- Power 5/2 for the reference transform at its natural ternary depth. -/
theorem sign_decay (s : ℕ) (hs : 0 < s) (x : ResidueGroup s) (hx : IsUnit x) :
    (s : ℝ) ^ 5 * ‖refLawDft s x‖ ^ 2 ≤ (2048 : ℝ) ^ 5 := by
  classical
  induction s using Nat.strong_induction_on with
  | h s ih =>
    let W := (univ : Finset (ResidueGroup s)).filter IsUnit
    obtain ⟨z, hz, hmax⟩ := exists_max_image W (fun y => ‖refLawDft s y‖ ^ 2)
      ⟨x, mem_filter.mpr ⟨mem_univ _, hx⟩⟩
    have hu : IsUnit z := (mem_filter.mp hz).2
    refine (mul_le_mul_of_nonneg_left (hmax x (mem_filter.mpr ⟨mem_univ _, hx⟩))
      (by positivity : (0 : ℝ) ≤ (s : ℝ) ^ 5)).trans ?_
    by_contra! he
    apply no_crest hu
    constructor
    · by_contra! hle
      have hle' : (s : ℝ) ≤ 2048 := by exact_mod_cast hle
      have h := pow_le_one₀ (norm_nonneg _) (norm_refLawDft_le_one s z) (n := 2)
      exact he.not_ge ((mul_le_of_le_one_right (by positivity) h).trans
        (pow_le_pow_left₀ (by positivity) hle' 5))
    · by_contra! hn
      have hz' := le_antisymm hn (norm_nonneg _)
      rw [hz'] at he
      norm_num at he
    · exact he
    · intro r hr hrs y hy
      rcases hrs.eq_or_lt with rfl | hlt
      · exact mul_le_mul_of_nonneg_left (hmax y (mem_filter.mpr ⟨mem_univ _, hy⟩))
          (by positivity)
      exact (ih _ hlt hr y hy).trans he.le

end CollatzLocal.Binary
end
