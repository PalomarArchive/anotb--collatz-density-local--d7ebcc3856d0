module

public import Level.Five.PriceMoment
public import Level.Five.PriceUpper

/-!
# Logarithmic growth under the four-letter shifts

Use an inverse exponent ρ and a mark price t above g/3. The growth
bound on each nested destination set gives a single weighted function
on the binary cube. Comparing its two mean estimates and accounting
for the relative errors in the lift gives the price inequality.
-/

@[expose] public section

namespace FourRoute

open Finset Real
open Route.Moment (volume)

/-- After taking logarithms the two lift errors cost at most two millionths. -/
private theorem price_log {d v ρ q p r : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ < 1)
    (hv : 0.9999997 * exp (-d) ≤ v)
    (h : v ^ ρ * exp (-q) ≤ 1.0000003 * exp (-d + p) * exp r) :
    (1 - ρ) * d ≤ q + p + r + 0.000002 := by
  have low : (-0.000001 : ℝ) ≤ log 0.9999997 := by
    refine le_trans ?_ (one_sub_inv_le_log_of_pos (by norm_num))
    norm_num
  have high : log 1.0000003 ≤ (0.000001 : ℝ) := by
    refine le_trans (log_le_sub_one_of_pos (by norm_num)) ?_
    norm_num
  have hlow : -0.000001 ≤ ρ * log 0.9999997 := by
    linarith only [mul_le_mul_of_nonneg_left low hρ.le, hρ₁]
  have h' := (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (by positivity) hv hρ.le) (exp_pos _).le).trans h
  have hlog := log_le_log (by positivity) h'
  rw [log_mul (by positivity) (by positivity), log_rpow (by positivity),
    log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity)] at hlog
  simp only [log_exp] at hlog
  linarith only [hlog, hlow, high]

/-- The estimate for any nested family covering the corresponding marked moves. -/
theorem price {m : ℕ} {X : Finset ℕ} {Y : ℕ → Finset ℕ} {d g ρ t : ℝ}
    (hX : X ⊆ range (2 ^ m)) (hρ : 0 < ρ) (hρ₁ : ρ < 1) (hg : 0 ≤ g)
    (hgap : g / 3 < t) (hvol : 0.9999997 * exp (-d) ≤ volume m X)
    (hnest : ∀ j < m, Y j ⊆ Y (j + 1))
    (hhit : ∀ x ∈ X, ∀ y < 2 ^ m, ∀ j ≤ m, Hit m j x y → y ∈ Y j)
    (hy : ∀ j ≤ m, volume m (Y j) ≤ 1.0000003 * exp (-d + (204 + (j : ℝ) / 3) * g)) :
    (1 - ρ) * d ≤ (1 - ρ) * m * t ^ 2 / (8 * ρ) + 204 * g + g / (3 * t - g) + 0.000002 := by
  let B := 1.0000003 * exp (-d + 204 * g)
  have hB : 0 ≤ B := by unfold B; positivity
  have hv (j : ℕ) (hj : j ≤ m) : volume m (Y j) ≤ B * exp (g * j / 3) := by
    refine (hy j hj).trans_eq ?_
    unfold B
    rw [mul_assoc, ← Real.exp_add,
      show -d + (204 + (j : ℝ) / 3) * g = -d + 204 * g + g * j / 3 by ring]
  obtain ⟨F, hF, hcost, hu⟩ := price_upper hg hB hgap hnest hv
  have hl := price_lower hX hρ hρ₁ (by linarith only [hg, hgap] : 0 ≤ t)
    (fun y _ => hF y) (by
      intro x hx y hy' j hj w hw he
      exact hcost j hj y (hhit x hx y hy' j hj ⟨j, le_rfl, w, hw, he⟩))
  have hr : 1 + g / (3 * t - g) ≤ exp (g / (3 * t - g)) := by
    rw [add_comm]
    exact Real.add_one_le_exp _
  have hratio := (price_ratio_le hg hgap).trans hr
  exact price_log hρ hρ₁ hvol (hl.trans (hu.trans (mul_le_mul_of_nonneg_left hratio hB)))

/-- Specialization to the destinations of at most j marks. -/
theorem price_dest {m : ℕ} {X : Finset ℕ} {d g ρ t : ℝ}
    (hX : X ⊆ range (2 ^ m)) (hρ : 0 < ρ) (hρ₁ : ρ < 1) (hg : 0 ≤ g)
    (hgap : g / 3 < t) (hvol : 0.9999997 * exp (-d) ≤ volume m X)
    (hy : ∀ j ≤ m, volume m (dest m X j) ≤ 1.0000003 * exp (-d + (204 + (j : ℝ) / 3) * g)) :
    (1 - ρ) * d ≤ (1 - ρ) * m * t ^ 2 / (8 * ρ) + 204 * g + g / (3 * t - g) + 0.000002 := by
  classical
  refine price (Y := dest m X) hX hρ hρ₁ hg hgap hvol ?_ ?_ hy
  · intro j _ y h
    unfold dest at h ⊢
    obtain ⟨hy', x, hx, k, hk, hm⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨hy', x, hx, k, Nat.le_succ_of_le hk, hm⟩
  · intro x hx y hy' j _ h
    exact mem_filter.mpr ⟨mem_range.mpr hy', x, hx, h⟩

end FourRoute
end
