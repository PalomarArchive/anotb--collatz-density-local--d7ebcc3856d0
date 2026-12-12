module

public import Level.Six.CollisionCore

/-!
# Charging a pair of colliding heads to its larger offset

Within a single residue fiber the multiplicity estimate bounds the
number of partners of a head with smaller or equal offset.
-/

@[expose] public section

open Finset

namespace CollatzPosDens.Band6

private theorem ordered_pairs (C : Finset (Finset ℕ)) :
    (#C : ℝ) ^ 2 ≤ 2 * ∑ β ∈ C, (#{γ ∈ C | height γ ≤ height β} : ℝ) := by
  let f (β γ : Finset ℕ) : ℝ := if height γ ≤ height β then 1 else 0
  have hf (β γ : Finset ℕ) : 1 ≤ f β γ + f γ β := by
    unfold f
    split_ifs <;> linarith
  have hsum : ∑ β ∈ C, ∑ γ ∈ C, f β γ =
      ∑ β ∈ C, (#{γ ∈ C | height γ ≤ height β} : ℝ) := by
    refine sum_congr rfl fun β _ => ?_
    simp only [f, sum_boole]
  calc
    (#C : ℝ) ^ 2 = ∑ _β ∈ C, ∑ _γ ∈ C, (1 : ℝ) := by
      simp only [sum_const, nsmul_eq_mul, mul_one, sq]
    _ ≤ ∑ β ∈ C, ∑ γ ∈ C, (f β γ + f γ β) :=
      sum_le_sum fun β _ => sum_le_sum fun γ _ => hf β γ
    _ = 2 * ∑ β ∈ C, (#{γ ∈ C | height γ ≤ height β} : ℝ) := by
      simp only [sum_add_distrib]
      rw [sum_comm (f := fun β γ => f γ β), hsum, two_mul]

private theorem partners {b d : ℕ} (y : ResidueGroup b) (β : Finset ℕ) :
    (#{γ ∈ {η ∈ heads b d | residue b η = y} | height γ ≤ height β} : ℝ) ≤
      2 ^ depth b * (height β + 1) * (3 : ℝ)⁻¹ ^ b + 1 := by
  let E := {γ ∈ heads b d | height γ ≤ height β}
  have he : ∀ γ ∈ E, γ ⊆ Icc 1 (depth b) ∧ #γ = d := by
    intro γ hγ
    obtain ⟨hc, hd, -⟩ := mem_heads.1 (mem_filter.1 hγ).1
    exact ⟨mem_powerset.1 hc, hd⟩
  have ho : ∀ γ ∈ E, 0 ≤ (setOffset γ : ℝ) ∧
      (setOffset γ : ℝ) < 0 + (height β + 1) := by
    intro γ hγ
    refine ⟨height_nonneg γ, ?_⟩
    change height γ < 0 + (height β + 1)
    linarith [(mem_filter.1 hγ).2]
  have hset : {γ ∈ {η ∈ heads b d | residue b η = y} | height γ ≤ height β} =
      {γ ∈ E | residue b γ = y} := by
    ext γ
    simp only [E, mem_filter]
    tauto
  rw [hset]
  exact card_filter_dyadicRed_setOffset_le b (depth b) d he
    (by linarith [height_nonneg β]) ho y

private theorem depth_bound {b : ℕ} (hb : 1 ≤ b) :
    (3 : ℝ) ^ b ≤ 2 * 2 ^ depth b := by
  have hH := one_le_shHeight hb
  rw [depth, ← pow_succ', Nat.sub_add_cancel hH]
  exact_mod_cast pow_three_le_two_pow_shHeight b

private theorem fiber_energy {b : ℕ} (hb : 1 ≤ b) (d : ℕ) (y : ResidueGroup b) :
    3 ^ b * gamma b d y ^ 2 ≤
      ((2 : ℝ) ^ depth b)⁻¹ *
        ∑ β ∈ heads b d with residue b β = y, (6 + 2 * height β) := by
  let C := {β ∈ heads b d | residue b β = y}
  set p := (2 : ℝ) ^ depth b with hp
  set q := (3 : ℝ) ^ b with hq
  have hp0 : 0 < p := by positivity
  have hq0 : 0 < q := by positivity
  have hq2 : q ≤ 2 * p := depth_bound hb
  have hmul : q * p⁻¹ ≤ 2 := by
    rw [← div_eq_mul_inv, div_le_iff₀ hp0]
    exact hq2
  change q * (p⁻¹ * (#C : ℝ)) ^ 2 ≤ p⁻¹ * ∑ β ∈ C, (6 + 2 * height β)
  calc
    _ = p⁻¹ * (q * p⁻¹ * (#C : ℝ) ^ 2) := by ring
    _ ≤ p⁻¹ * (q * p⁻¹ *
        (2 * ∑ β ∈ C, (#{γ ∈ C | height γ ≤ height β} : ℝ))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (ordered_pairs C) (by positivity)) (by positivity)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [← mul_assoc, mul_sum]
      refine sum_le_sum fun β _ => ?_
      have h := partners (d := d) y β
      rw [inv_pow, ← hq, ← hp] at h
      refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ q * p⁻¹ * 2)).trans ?_
      calc
        _ = 2 * (height β + 1) + 2 * (q * p⁻¹) := by field_simp
        _ ≤ _ := by linarith

/-- Degree-aggregated collision energy is bounded by a first moment. -/
theorem gamma_energy {b : ℕ} (hb : 1 ≤ b) (S : Finset ℕ) :
    ∑ d ∈ S, 3 ^ b * ∑ y, gamma b d y ^ 2 ≤
      ((2 : ℝ) ^ depth b)⁻¹ * ∑ β ∈ kept b S, (6 + 2 * height β) := by
  rw [kept, sum_biUnion (heads_disjoint b S), mul_sum]
  refine sum_le_sum fun d _ => ?_
  rw [mul_sum]
  refine (sum_le_sum fun y _ => fiber_energy hb d y).trans ?_
  rw [← mul_sum, sum_fiberwise]

end CollatzPosDens.Band6
end
