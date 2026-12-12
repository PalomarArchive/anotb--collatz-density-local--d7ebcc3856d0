module

public import Level.Five.EarlyPack

/-!
# Positive tests against the parent family

A function at the ambient precision is tested on the integer sources
of the valid parents. The spacing estimate is needed at the precision
on which the function depends, even if the words are much longer.
-/

@[expose] public section

namespace CollatzLocal.Five

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime

variable {D q t j : ℕ} {W : Finset BWord}

/-- Average weighted by valid parents, without normalizing their total mass. -/
noncomputable def weigh (t : ℕ) (W : Finset BWord) (f : ResidueGroup D → ℝ) : ℝ :=
  ∑ w ∈ W, rawTerm t w * f ((bsrc w t).num : ResidueGroup D)

theorem weigh_add (t : ℕ) (W : Finset BWord) (f g : ResidueGroup D → ℝ) :
    weigh t W (fun y => f y + g y) = weigh t W f + weigh t W g := by
  simp only [weigh, mul_add, sum_add_distrib]

theorem weigh_sub (t : ℕ) (W : Finset BWord) (f g : ResidueGroup D → ℝ) :
    weigh t W (fun y => f y - g y) = weigh t W f - weigh t W g := by
  simp only [weigh, mul_sub, sum_sub_distrib]

theorem weigh_mono {f g : ResidueGroup D → ℝ} (h : ∀ y, f y ≤ g y) :
    weigh t W f ≤ weigh t W g :=
  sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (h _) (rawTerm_nonneg _ _)

theorem weigh_abs (t : ℕ) (W : Finset BWord) (f : ResidueGroup D → ℝ) :
    |weigh t W f| ≤ weigh t W (fun y => |f y|) := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun w _ => ?_)
  rw [abs_mul, abs_of_nonneg (rawTerm_nonneg _ _)]

theorem weigh_lift (t : ℕ) (W : Finset BWord) (h : q ≤ D) (f : ResidueGroup q → ℝ) :
    weigh t W (f ∘ residueReduction h) = weigh t W f := by
  simp only [weigh, Function.comp_apply, residueReduction_intCast]

theorem weigh_sq (t : ℕ) (W : Finset BWord) (f : ResidueGroup D → ℝ) :
    weigh t W f ^ 2 ≤ (∑ w ∈ W, rawTerm t w) * weigh t W (fun y => f y ^ 2) := by
  let a (w : BWord) := Real.sqrt (rawTerm t w)
  let b (w : BWord) := f ((bsrc w t).num : ResidueGroup D)
  have ha (w : BWord) : a w ^ 2 = rawTerm t w := Real.sq_sqrt (rawTerm_nonneg _ _)
  have he (w : BWord) : a w * (a w * b w) = rawTerm t w * b w := by rw [← mul_assoc, ← sq, ha]
  have h := sum_mul_sq_le_sq_mul_sq W a (fun w => a w * b w)
  simp only [he, mul_pow, ha] at h
  exact h

/-- Invariance on the fibers of reduction to q digits. -/
def Through (h : q ≤ D) (f : ResidueGroup D → ℝ) : Prop :=
  ∀ ⦃u v : ResidueGroup D⦄, residueReduction h u = residueReduction h v → f u = f v

theorem Through.factor {h : q ≤ D} {f : ResidueGroup D → ℝ} (hf : Through h f) :
    ∃ g : ResidueGroup q → ℝ, f = g ∘ residueReduction h := by
  refine ⟨fun x => f (x.val : ResidueGroup D), ?_⟩
  ext x
  apply hf
  rw [residueReduction_natCast, ZMod.natCast_zmod_val]

theorem Through.add {h : q ≤ D} {f g : ResidueGroup D → ℝ} (hf : Through h f)
    (hg : Through h g) : Through h (fun x => f x + g x) := by
  intro x y hxy
  simp only [hf hxy, hg hxy]

theorem Through.sub {h : q ≤ D} {f g : ResidueGroup D → ℝ} (hf : Through h f)
    (hg : Through h g) : Through h (fun x => f x - g x) := by
  intro x y hxy
  simp only [hf hxy, hg hxy]

/-- Domination by K times uniform probability. -/
def Spaced (q : ℕ) (K : ℝ) (t : ℕ) (W : Finset BWord) : Prop :=
  ∀ g : ResidueGroup q → ℝ, weigh t W (fun y => |g y|) ≤ K * residueAvg q (fun y => |g y|)

variable {K : ℝ}

theorem Spaced.abs_le (hs : Spaced q K t W) {h : q ≤ D}
    {f : ResidueGroup D → ℝ} (hf : Through h f) :
    |weigh t W f| ≤ K * residueAvg D (fun y => |f y|) := by
  obtain ⟨g, rfl⟩ := hf.factor
  rw [weigh_lift]
  rw [show (fun y => |(g ∘ residueReduction h) y|) = ((fun y => |g y|) ∘ residueReduction h)
    from rfl, residueAvg_comp_residueReduction]
  exact (weigh_abs t W g).trans (hs g)

theorem Spaced.sq_le (hs : Spaced q K t W) {h : q ≤ D}
    {f : ResidueGroup D → ℝ} (hf : Through h f) :
    weigh t W f ^ 2 ≤ (∑ w ∈ W, rawTerm t w) * (K * residueAvg D (fun y => f y ^ 2)) := by
  have h2 : Through h (fun y => f y ^ 2) := fun _ _ he => congrArg (fun a => a ^ 2) (hf he)
  have hg := hs.abs_le h2
  simp only [abs_pow, sq_abs] at hg
  exact (weigh_sq _ _ _).trans (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hg)
    (sum_nonneg fun _ _ => rawTerm_nonneg _ _))

theorem spaced_of_counts {S : ℕ} {C : Finset ℕ} (ht : 1 ≤ t)
    (hw : ∀ w ∈ W, w.length = S ∧ ones w ∈ C ∧ (boff w : ℝ) ≤ 0.7502)
    (hs : ∀ d ∈ C, (3 : ℝ) ^ (q + d) / 2 ^ S ≤ 1 / 2 ^ 40)
    (hk : 0.751 * C.card ≤ K) : Spaced q K t W := by
  intro g
  let a := residueAvg q (fun y => |g y|)
  have ha : 0 ≤ a := by unfold a; rw [residueAvg_def]; positivity
  unfold weigh
  rw [← sum_fiberwise_of_maps_to (s := W) (t := C) (g := ones)
    (fun _ h => (hw _ h).2.1)]
  calc
    _ ≤ ∑ _d ∈ C, 0.751 * a := by
      refine sum_le_sum fun d hd => ?_
      have hl (w : BWord) (he : w ∈ W.filter (fun w => ones w = d)) :
          w.length = S ∧ ones w = d ∧ (boff w : ℝ) ≤ 0.7502 := by
        obtain ⟨h, he⟩ := mem_filter.mp he
        exact ⟨(hw _ h).1, he, (hw _ h).2.2⟩
      have he := class_sum_le ht (A' := 0.7502) (by norm_num) _ hl g
      simp only [rawTerm, ite_mul, zero_mul]
      exact he.trans (mul_le_mul_of_nonneg_right (by linarith only [hs d hd]) ha)
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, ← mul_assoc, mul_comm _ (0.751 : ℝ)]
      exact mul_le_mul_of_nonneg_right hk ha

theorem Early.spaced (ht : 1 ≤ t) {x : Entry.Stage} (ha : x.At) (hv : x.Valid)
    (hw : W ⊆ row5.fam x.j) : Spaced x.Q x.K t W := by
  let C := Icc (x.S / 2 - x.R) (x.S / 2 + x.R)
  obtain ⟨hs, hr, _⟩ := ha
  have hj := hv.1.le
  refine spaced_of_counts (C := C) (S := x.S) ht ?_ ?_ ?_
  · intro w h
    have hh := hw h
    obtain ⟨hl, hu, _⟩ := family_shape hj hh
    refine ⟨(Sched.fam_length hh).trans ((row5_length x.j).trans hs.symm), mem_Icc.mpr ?_,
      (offset hj hh).trans (by norm_num)⟩
    omega
  · intro d hd
    have := (mem_Icc.mp hd).2
    exact pack hv (by omega)
  · have hk : x.K = Entry.bound x.R := hv.2.2.2.2.2.2.1
    have he : 751 * C.card ≤ 1000 * x.K := by
      rw [hk, Entry.bound]
      unfold C
      rw [Nat.card_Icc]
      omega
    have he' : 751 * (C.card : ℝ) ≤ 1000 * x.K := by exact_mod_cast he
    linarith only [he']

end CollatzLocal.Five
end
