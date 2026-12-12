module

public import Level.Dyadic.EnergyQuarter
public import Level.Dyadic.Order
public import Mathlib.Algebra.Order.Chebyshev

/-!
# Average cancellation after a binary skip

The skipped word selects a frequency by its number of ones. Each frequency
has controlled multiplicity and their image avoids its negative. The quarter
energy bound and Cauchy–Schwarz then control the sum of the absolute weights.
-/

@[expose] public section
namespace CollatzLocal.Binary
open Finset CollatzPosDens.Level.FixedTime

private theorem spread_energy {h u K : ℕ} (hh : 3 ≤ h) (hk : 0 < K) (hu : K ^ 2 ≤ u)
    (a : ZMod (2 ^ h)) (ha : IsUnit a) :
    ∑ w ∈ allWords u, ∑ j ∈ range (h+1), ‖band h j (a * 3^(ones w))‖^2 ≤
      (2:ℝ)^u * (1/(2:ℝ)^(h-2) + 1/(K:ℝ)) * ((2:ℝ)^h * 2^h / 4) := by
  let f (w : BWord) := a * 3^(ones w)
  let S := (allWords u).image f
  let E (x : ZMod (2^h)) := ∑ j ∈ range (h+1), ‖band h j x‖^2
  have ho : ∀ x ∈ S, Odd x.val := by
    intro x hx
    obtain ⟨w, _, rfl⟩ := mem_image.mp hx
    exact order_odd hh a ha (ones w)
  have hd : ∀ x ∈ S, -x ∉ S := by
    intro x hx hn
    obtain ⟨w, _, rfl⟩ := mem_image.mp hx
    obtain ⟨v, _, hv⟩ := mem_image.mp hn
    exact no_neg_order hh a ha (ones w) (ones v) hv.symm
  have he : ∑ x ∈ S, E x ≤ (2:ℝ)^h * 2^h / 4 :=
    energy_quarter (by omega) S ho hd
  have hm : ∀ w ∈ allWords u, f w ∈ S := fun _ hw => mem_image_of_mem f hw
  change ∑ w ∈ allWords u, E (f w) ≤ _
  rw [← sum_fiberwise_of_maps_to' hm E]
  calc _ ≤ (2:ℝ)^u * (1/(2:ℝ)^(h-2) + 1/(K:ℝ)) * ∑ x ∈ S, E x := by
          rw [mul_sum]
          refine sum_le_sum fun x _ => ?_
          rw [sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (order_spread hh hk hu a ha x)
            (sum_nonneg fun _ _ => sq_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_left he (by positivity)

/-- Joint Cauchy–Schwarz in the skipped word and the next block's weight. -/
theorem spread {h u K : ℕ} (hh : 3 ≤ h) (hk : 0 < K) (hu : K ^ 2 ≤ u)
    (a : ZMod (2 ^ h)) (ha : IsUnit a) :
    (∑ w ∈ allWords u, ∑ j ∈ range (h+1), ‖band h j (a * 3^(ones w))‖)^2 ≤
      ((2:ℝ)^u * 2^h)^2 * (((h:ℝ)+1)/4 * (1/(2:ℝ)^(h-2) + 1/(K:ℝ))) := by
  have hc := sq_sum_le_card_mul_sum_sq (s := (allWords u) ×ˢ range (h+1))
    (f := fun p => ‖band h p.2 (a * 3^(ones p.1))‖)
  rw [sum_product, sum_product, card_product, card_allWords, card_range] at hc
  push_cast at hc
  refine hc.trans ((mul_le_mul_of_nonneg_left (spread_energy hh hk hu a ha)
    (by positivity : 0 ≤ (2:ℝ)^u * ((h:ℝ)+1))).trans_eq ?_)
  ring

/-- When the period is at most the binomial scale, the normalized sum
is bounded by any nonnegative `ε` with `2(h+1) ≤ ε² 2^h`. -/
theorem spread_small {h u K : ℕ} (hh : 3 ≤ h) (hk : 0 < K) (hu : K ^ 2 ≤ u)
    (a : ZMod (2 ^ h)) (ha : IsUnit a) (he : (2 : ℕ) ^ (h - 2) ≤ K)
    (ε : ℝ) (hε : 0 ≤ ε) (hnum : 2 * ((h : ℝ) + 1) ≤ ε ^ 2 * 2 ^ h) :
    ∑ w ∈ allWords u, ∑ j ∈ range (h+1), ‖band h j (a * 3^(ones w))‖ ≤
      ε * ((2:ℝ)^u * 2^h) := by
  have hc : (2:ℝ)^(h-2) ≤ K := by exact_mod_cast he
  have hb := one_div_le_one_div_of_le (by positivity) hc
  have hp : (2:ℝ)^h = 2^(h-2) * 4 := by
    calc _ = (2:ℝ)^(h-2+2) := by rw [Nat.sub_add_cancel (by omega : 2 ≤ h)]
      _ = _ := by rw [pow_add]; ring
  have hn : ((h:ℝ)+1)/4 * (1/(2:ℝ)^(h-2) + 1/(K:ℝ)) ≤ ε^2 := by
    calc _ ≤ ((h:ℝ)+1)/4 * (1/(2:ℝ)^(h-2) + 1/(2:ℝ)^(h-2)) :=
              mul_le_mul_of_nonneg_left (add_le_add_right hb _) (by positivity)
      _ = 2*((h:ℝ)+1) / 2^h := by rw [hp]; ring
      _ ≤ ε^2 := (div_le_iff₀ (by positivity)).mpr hnum
  refine le_of_sq_le_sq ((spread hh hk hu a ha).trans ?_) (by positivity)
  exact (mul_le_mul_of_nonneg_left hn (sq_nonneg ((2:ℝ)^u * 2^h))).trans_eq (by ring)

end CollatzLocal.Binary
end
