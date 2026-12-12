module

public import Level.FixedTime.Propagation
public import Level.Five.EntryPriceDefs

/-!
# The binary families before the final visit

The block indexed by j in Entry is appended to generation j. In
Sched it is consequently block j+1. At generation 95 the radius
schedule restarts. Only B and r of Sched enter the prefix families.
-/

@[expose] public section
namespace CollatzLocal.Five

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime

def prefixLength : ℕ → ℕ
  | 0 => 177241
  | j + 1 => Entry.B j

def prefixRadius : ℕ → ℕ
  | 0 => 1263
  | j + 1 =>
    if j ≤ 95 then Entry.r j
    else Nat.sqrt ((9 * Entry.S j * (150 + (j - 95)) - 1) / 600) + 1

/-- The visit data are assigned separately, after the length is chosen. -/
noncomputable def row5 : Sched where
  B := prefixLength
  r := prefixRadius
  k := fun j => (Entry.S j + 2047) / 2048
  lmax := fun _ => 0
  zeta := fun _ => 0
  mT := fun _ => 0
  dT := fun _ => 0

theorem row5_length (j : ℕ) : row5.S j = Entry.S j := by
  induction j with
  | zero => simp [Sched.S, sumUpTo, row5, prefixLength, Entry.S]
  | succ j ih =>
    have hs : row5.S (j + 1) = row5.S j + row5.B (j + 1) := by
      simp only [Sched.S, sumUpTo, sum_range_succ]
    rw [hs, ih, Entry.S_next]
    rfl

theorem row5_block (j : ℕ) : row5.B (j + 1) = Entry.B j := rfl

theorem row5_radius {j : ℕ} (hj : j ≤ 95) : row5.r (j + 1) = Entry.r j := by
  simp [row5, prefixRadius, hj]

/-- An unweighted residue test. The factors are the slopes of the
binary words whose source is integral. -/
noncomputable def rawTerm (t : ℚ) (w : BWord) : ℝ :=
  if BValid t w then (bwt w : ℝ) else 0

noncomputable def massAt (t : ℕ) (j : ℕ) : ℝ :=
  ∑ w ∈ row5.fam j, rawTerm t w

noncomputable def groupMass (q : ℕ) (V : Finset BWord) (y : ResidueGroup q) : ℝ :=
  ∑ w ∈ V, bT q 0 w (fun _ => 1) y

theorem rawTerm_nonneg (t : ℚ) (w : BWord) : 0 ≤ rawTerm t w := by
  unfold rawTerm
  split
  · exact Rat.cast_nonneg.mpr (bwt_pos w).le
  · exact le_rfl

theorem massAt_nonneg (t j : ℕ) : 0 ≤ massAt t j :=
  sum_nonneg fun w _ => rawTerm_nonneg _ w

theorem rawTerm_append (t : ℕ) (w v : BWord) :
    rawTerm t (w ++ v) = rawTerm t w * rawTerm (bsrc w t) v := by
  have h := bvalid_append_iff (n := (t : ℤ)) (u := w) (v := v)
  push_cast at h
  simp only [rawTerm, h, bwt_append, Rat.cast_mul, ite_mul, mul_ite, zero_mul, mul_zero]
  split_ifs <;> simp_all

variable {q j : ℕ} {V : Finset BWord} {σ : Sched}

theorem groupMass_mean (hq : ∀ w ∈ V, ones w ≤ q) :
    residueAvg q (groupMass q V) = bmass V := by
  unfold groupMass
  rw [residueAvg_sum, bmass]
  refine sum_congr rfl fun w hw => ?_
  have h : 0 + ones w ≤ q := by rw [zero_add]; exact hq w hw
  rw [residueAvg_bT h, residueAvg_const, mul_one]

theorem groupMass_cast (hq : ∀ w ∈ V, ones w ≤ q) (t : ℕ) :
    groupMass q V (t : ResidueGroup q) = ∑ w ∈ V, rawTerm t w := by
  refine sum_congr rfl fun w hw => ?_
  have h : 0 + ones w ≤ q := by rw [zero_add]; exact hq w hw
  have hc := bT_intCast h (fun _ => 1) (t : ℤ)
  push_cast at hc
  simpa only [rawTerm, mul_one] using hc

theorem groupMass_nonneg (V : Finset BWord) (y : ResidueGroup q) :
    0 ≤ groupMass q V y :=
  sum_nonneg fun _ _ => bT_nonneg (fun _ => zero_le_one) _

theorem family_sum (σ : Sched) (j : ℕ) (f : BWord → ℝ) :
    ∑ u ∈ σ.fam (j + 1), f u = ∑ w ∈ σ.fam j, ∑ v ∈ σ.blk (j + 1), f (w ++ v) := by
  rw [Sched.fam, sum_image, sum_product]
  rintro ⟨u, v⟩ huv ⟨u', v'⟩ huv' h
  simp only [coe_product, Set.mem_prod, mem_coe] at huv huv'
  have hl : u.length = u'.length := by rw [Sched.fam_length huv.1, Sched.fam_length huv'.1]
  obtain ⟨rfl, rfl⟩ := List.append_inj (show u ++ v = u' ++ v' from h) hl
  rfl

theorem family_fair_mass (σ : Sched) (j : ℕ) :
    bmass (σ.fam (j + 1)) = bmass (σ.fam j) * bmass (σ.blk (j + 1)) := by
  unfold bmass
  rw [family_sum, sum_mul]
  refine sum_congr rfl fun w _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [List.length_append, pow_add, mul_inv]

theorem family_weight (t j : ℕ) :
    massAt t (j + 1) =
      ∑ w ∈ row5.fam j, rawTerm t w * ∑ v ∈ row5.blk (j + 1), rawTerm (bsrc w t) v := by
  unfold massAt
  rw [family_sum]
  exact sum_congr rfl fun w _ => by simp only [mul_sum, rawTerm_append]

end CollatzLocal.Five
end
