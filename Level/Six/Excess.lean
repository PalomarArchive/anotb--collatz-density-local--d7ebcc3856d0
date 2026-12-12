module

public import Level.FixedTime.Transfer

/-!
# Transport of excess under a common precision shift

A single split of the reference density gives the same two branches at all
three levels. The mean of the excess therefore decreases under a common
shift. The square estimate is needed only on the unshifted band.
-/

@[expose] public section

namespace CollatzPosDens.Level.FixedTime

/-- The part of a shifted band difference beyond a multiple of the
reference density at the shift level. -/
noncomputable abbrev refExcess {a b : ℕ} (hab : a ≤ b) (c : ℕ) (η : ℝ)
    (y : ResidueGroup (b + c)) : ℝ :=
  max (|refDensity (b + c) y -
      refDensity (a + c) (residueReduction (Nat.add_le_add_right hab c) y)| -
    η * refDensity c (residueReduction (Nat.le_add_left c b) y)) 0

private noncomputable def branchWeight (v : BWord) (n : ℤ) : ℝ :=
  if BValid (n : ℚ) v then (bwt v : ℝ) else 0

private theorem branchWeight_nonneg (v : BWord) (n : ℤ) : 0 ≤ branchWeight v n := by
  unfold branchWeight
  split
  · exact_mod_cast (bwt_pos v).le
  · exact le_rfl

private theorem bT_branch {Q k : ℕ} {v : BWord} (h : k + ones v ≤ Q)
    (g : ResidueGroup k → ℝ) (n : ℤ) :
    bT Q k v g (n : ResidueGroup Q) =
      branchWeight v n * g ((bsrc v n).num : ResidueGroup k) := by
  rw [bT_intCast h]
  unfold branchWeight
  split <;> simp

private theorem density_split (k : ℕ) (n : ℤ) :
    refDensity (k + 1) (n : ResidueGroup (k + 1)) =
      branchWeight [true] n * refDensity k ((bsrc [true] n).num : ResidueGroup k) +
      branchWeight [false] n *
        refDensity (k + 1) ((bsrc [false] n).num : ResidueGroup (k + 1)) := by
  rw [refDensity_eq_binary (Q := k + 1) (by omega), Nat.add_sub_cancel,
    bT_branch (by simp [ones]) _ n, bT_branch (by simp [ones]) _ n]

private theorem excess_two_branches {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (η x₁ x₂ y₁ y₂ z₁ z₂ : ℝ) :
    max (|p*x₁ + q*x₂ - (p*y₁ + q*y₂)| - η*(p*z₁ + q*z₂)) 0 ≤
      p * max (|x₁ - y₁| - η*z₁) 0 + q * max (|x₂ - y₂| - η*z₂) 0 := by
  apply max_le
  · calc
      _ = |p*(x₁-y₁) + q*(x₂-y₂)| - η*(p*z₁ + q*z₂) := by
        rw [show p*x₁ + q*x₂ - (p*y₁ + q*y₂) = p*(x₁-y₁) + q*(x₂-y₂) by ring]
      _ ≤ |p*(x₁-y₁)| + |q*(x₂-y₂)| - η*(p*z₁ + q*z₂) :=
        sub_le_sub (abs_add_le _ _) le_rfl
      _ = p*(|x₁-y₁| - η*z₁) + q*(|x₂-y₂| - η*z₂) := by
        rw [abs_mul, abs_mul, abs_of_nonneg hp, abs_of_nonneg hq]
        ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hp)
        (mul_le_mul_of_nonneg_left (le_max_left _ _) hq)
  · exact add_nonneg (mul_nonneg hp (le_max_right _ _)) (mul_nonneg hq (le_max_right _ _))

/-- Pointwise comparison with the two one-bit transfers. -/
theorem excess_step {a b : ℕ} (hab : a ≤ b) (c : ℕ) (η : ℝ)
    (y : ResidueGroup (b + (c + 1))) :
    refExcess hab (c + 1) η y ≤
      bT (b + (c + 1)) (b + c) [true] (refExcess hab c η) y +
      bT (b + (c + 1)) (b + (c + 1)) [false] (refExcess hab (c + 1) η) y := by
  obtain ⟨n, rfl⟩ : ∃ n : ℤ, (n : ResidueGroup (b + (c + 1))) = y := ⟨y.val, by simp⟩
  rw [bT_branch (by simp [ones, Nat.add_assoc]) _ n, bT_branch (by simp [ones]) _ n]
  simp only [refExcess, residueReduction_intCast]
  change max (|refDensity (b + c + 1) (n : ResidueGroup (b + c + 1)) -
      refDensity (a + c + 1) (n : ResidueGroup (a + c + 1))| -
    η * refDensity (c + 1) (n : ResidueGroup (c + 1))) 0 ≤ _
  rw [density_split (b + c) n, density_split (a + c) n, density_split c n]
  exact excess_two_branches (branchWeight_nonneg _ _) (branchWeight_nonneg _ _) η _ _ _ _ _ _

/-- Each branch contributes half its mean, including the branch at the current level. -/
theorem excess_avg_step {a b : ℕ} (hab : a ≤ b) (c : ℕ) (η : ℝ) :
    residueAvg (b + (c + 1)) (refExcess hab (c + 1) η) ≤
      residueAvg (b + c) (refExcess hab c η) := by
  have h := residueAvg_mono (excess_step hab c η)
  rw [residueAvg_add, residueAvg_bT (by simp [ones, Nat.add_assoc]),
    residueAvg_bT (by simp [ones])] at h
  norm_num at h
  linarith only [h]

/-- A common shift by any number of digits does not increase the mean excess. -/
theorem excess_avg_le_unshifted {a b : ℕ} (hab : a ≤ b) (c : ℕ) (η : ℝ) :
    residueAvg (b + c) (refExcess hab c η) ≤ residueAvg b (refExcess hab 0 η) := by
  induction c with
  | zero => exact le_rfl
  | succ c ih => exact (excess_avg_step hab c η).trans ih

private theorem excess_sq {η : ℝ} (hη : 0 < η) (x y : ℝ) :
    max (|x + y| - η) 0 ≤ x ^ 2 / (4 * η) + |y| := by
  have h : |x| - η ≤ x ^ 2 / (4 * η) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith only [sq_nonneg (|x| - 2 * η), sq_abs x]
  exact max_le (by linarith only [h, abs_add_le x y]) (by positivity)

/-- An unshifted decomposition with a mean-square bound and a mean absolute
error controls the excess at every shifted precision. -/
theorem excess_avg_le {a b : ℕ} (hab : a ≤ b) (c : ℕ) {η δ ε : ℝ} (hη : 0 < η)
    (g f : ResidueGroup b → ℝ)
    (hdec : ∀ y, refDensity b y - refDensity a (residueReduction hab y) = g y + f y)
    (hg : residueAvg b (fun y => g y ^ 2) ≤ δ ^ 2)
    (hf : residueAvg b (fun y => |f y|) ≤ ε) :
    residueAvg (b + c) (refExcess hab c η) ≤ δ ^ 2 / (4 * η) + ε := by
  refine (excess_avg_le_unshifted hab c η).trans ?_
  have hpt (y : ResidueGroup b) : refExcess hab 0 η y ≤ g y ^ 2 / (4 * η) + |f y| := by
    have h0 (z : ResidueGroup 0) : refDensity 0 z = 1 := by simp [refDensity]
    unfold refExcess
    rw [h0, mul_one]
    change max (|refDensity b y - refDensity a (residueReduction hab y)| - η) 0 ≤ _
    rw [hdec]
    exact excess_sq hη _ _
  refine (residueAvg_mono hpt).trans ?_
  have hdiv : residueAvg b (fun y => g y ^ 2 / (4 * η)) =
      residueAvg b (fun y => g y ^ 2) / (4 * η) := by
    rw [residueAvg_def, residueAvg_def, ← Finset.sum_div, mul_div_assoc]
  rw [residueAvg_add, hdiv]
  exact add_le_add (div_le_div_of_nonneg_right hg (by positivity)) hf

end CollatzPosDens.Level.FixedTime
end
