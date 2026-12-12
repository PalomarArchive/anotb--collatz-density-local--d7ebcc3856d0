module

public import Level.Five.Filters
public import Level.Five.ParentTest

/-!
# Combining the retained and discarded parts of consecutive bands

On disjoint conductor intervals the squared means of the retained
parts add. For the discarded parts we add absolute means. A parent
test costs the square root of its mass for the first error and uses
only the spacing bound for the second.
-/

@[expose] public section
namespace CollatzLocal.Five

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime

variable {D l m n : ℕ} {f g : ResidueGroup D → ℝ} {E E' R R' : ℝ}

/-- Mean square and absolute mean bounds on two summands of the
difference of the conditional expectations at levels n and m. -/
def BandBound (m n : ℕ) (f : ResidueGroup D → ℝ) (E R : ℝ) : Prop :=
  ∃ g : ResidueGroup D → ℝ, proj n g = g ∧ proj m g = 0 ∧
    residueAvg D (fun y => g y ^ 2) ≤ E ∧
    residueAvg D (fun y => |detail m n f y - g y|) ≤ R

theorem BandBound.empty (m : ℕ) (f : ResidueGroup D → ℝ) : BandBound m m f 0 0 := by
  refine ⟨fun _ => 0, proj_const m 0, proj_const m 0, ?_, ?_⟩ <;> simp [detail]

theorem BandBound.mono (hc : BandBound m n f E R) (he : E ≤ E') (hr : R ≤ R') :
    BandBound m n f E' R' := by
  obtain ⟨a, ha, hb, h₁, h₂⟩ := hc
  exact ⟨a, ha, hb, h₁.trans he, h₂.trans hr⟩

theorem BandBound.congr (hc : BandBound m n f E R) (he : detail m n f = detail m n g) :
    BandBound m n g E R := by
  unfold BandBound at *
  simpa only [he] using hc

theorem BandBound.of_detail (hmn : m ≤ n) (f g : ResidueGroup D → ℝ)
    (he : residueAvg D (fun y => detail m n g y ^ 2) ≤ E)
    (hr : residueAvg D (fun y => |f y - g y|) ≤ R) : BandBound m n f E (2 * R) := by
  refine ⟨detail m n g, proj_detail_eq hmn le_rfl _, proj_detail_zero le_rfl hmn _, he, ?_⟩
  have h := residueAvg_abs_detail_le m n (fun y => f y - g y)
  rw [detail_sub] at h
  exact h.trans (mul_le_mul_of_nonneg_left hr (by norm_num))

theorem BandBound.join (hlm : l ≤ m) (hmn : m ≤ n)
    (hc : BandBound l m f E R) (hd : BandBound m n f E' R') :
    BandBound l n f (E + E') (R + R') := by
  obtain ⟨a, ha, ha0, ha₁, ha₂⟩ := hc
  obtain ⟨b, hb, hb0, hb₁, hb₂⟩ := hd
  refine ⟨fun y => a y + b y, ?_, ?_, ?_, ?_⟩
  · rw [proj_add, proj_of_fixed_of_le hmn ha, hb]
  · rw [proj_add, ha0, proj_zero_of_le hlm hb0]
    ext y
    simp
  · have ho := orthogonal_of_proj ha hb0
    have he : (fun y => (a y + b y) ^ 2) =
        fun y => a y ^ 2 + b y ^ 2 + (a y * b y + a y * b y) := by
      funext y
      ring
    rw [he, residueAvg_add, residueAvg_add, residueAvg_add, ho, add_zero, add_zero]
    exact add_le_add ha₁ hb₁
  · have he (y : ResidueGroup D) :
        |detail l n f y - (a y + b y)| ≤
          |detail l m f y - a y| + |detail m n f y - b y| := by
      rw [← detail_telescope l m n f, add_sub_add_comm]
      exact abs_add_le _ _
    exact (residueAvg_mono he).trans ((residueAvg_add _ _).trans_le (add_le_add ha₂ hb₂))

theorem through_fixed (hn : n ≤ D) (hf : proj n f = f) : Through hn f := by
  intro x y he
  rw [← hf]
  exact proj_eq_of_residueReduction_eq hn f he

theorem BandBound.test {t : ℕ} {W : Finset BWord} {K : ℝ}
    (hc : BandBound m n f E R) (hmn : m ≤ n) (hn : n ≤ D)
    (hs : Spaced n K t W) (hk : 0 ≤ K) :
    |weigh t W (detail m n f)| ≤
      √(K * E) * √(∑ w ∈ W, rawTerm t w) + K * R := by
  obtain ⟨a, ha, _, he, hr⟩ := hc
  have he' : |weigh t W a| ≤ √(K * E) * √(∑ w ∈ W, rawTerm t w) := by
    have hp : 0 ≤ residueAvg D (fun y => a y ^ 2) := by rw [residueAvg_def]; positivity
    have ht : 0 ≤ ∑ w ∈ W, rawTerm t w := sum_nonneg fun _ _ => rawTerm_nonneg _ _
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [sq_abs, mul_pow, Real.sq_sqrt (mul_nonneg hk (hp.trans he)), Real.sq_sqrt ht, mul_comm]
    exact (hs.sq_le (through_fixed hn ha)).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he hk) ht)
  have hr' : |weigh t W (fun y => detail m n f y - a y)| ≤ K * R :=
    (hs.abs_le ((through_fixed hn (proj_detail_eq hmn le_rfl f)).sub
      (through_fixed hn ha))).trans (mul_le_mul_of_nonneg_left hr hk)
  rw [weigh_sub] at hr'
  have hu := (abs_add_le _ _).trans (add_le_add he' hr')
  rw [add_sub_cancel] at hu
  exact hu

end CollatzLocal.Five
end
