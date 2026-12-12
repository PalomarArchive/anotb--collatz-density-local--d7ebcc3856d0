module

public import Level.Dyadic.Peak
public import Level.Dyadic.Center
public import Level.Dyadic.Long
public import Level.Dyadic.Short
public import Level.Dyadic.Cases

/-!
# The two alternatives at a peak

On a short skip the following two bits suffice. For a long skip,
first bound the exceptional skip words by their unconditioned mass.
Only the other words enter the estimate with the binary characters.
-/

@[expose] public section
namespace CollatzLocal.Binary
open Finset CollatzPosDens CollatzPosDens.Level.FixedTime

private theorem weighted {s A h u : ℕ} {M c R : ℝ} {S : Finset BWord}
    (hp : Peak s A M) (hs : 0 < s) (hm : 0 < M) (hc : 0 < c)
    {a : ResidueGroup s} (ha : IsUnit a)
    (hz : ∀ w ∈ S, (ones w : ℝ) + h + c * s ≤ s)
    (hw : ∑ w ∈ S, totalWeight s h (3 ^ (ones w) * a) ≤ R * c ^ A * ((2 : ℝ) ^ u * 2 ^ h)) :
    ∑ w ∈ S, ‖refLawDft s (3^(ones w)*a)‖ ≤ R*(2:ℝ)^u*M := by
  apply le_of_mul_le_mul_left _ (show 0 < (2:ℝ)^h*c^A by positivity)
  rw [mul_sum]
  calc
    _ ≤ ∑ w ∈ S, totalWeight s h (3^(ones w)*a)*M := by
      apply sum_le_sum
      intro w h1
      rw [_root_.mul_right_comm]
      exact envelope hp hs hc (hz _ h1) ha
    _ = (∑ w ∈ S, totalWeight s h (3^(ones w)*a))*M := (sum_mul _ _ _).symm
    _ ≤ _ := (mul_le_mul_of_nonneg_right hw hm.le).trans_eq (by ring)

private theorem short_drop {s A u : ℕ} {a : ℤ} {M : ℝ}
    (hp : Peak s A M) (hs : 2 ^ 18 < s) (hm : 0 < M) (hA : A ≤ 3)
    (ha : Odd a) (hb : 2 ^ (u + 1) * |a| ≤ (3 : ℤ) ^ s) (hi : IsUnit (a : ResidueGroup s))
    (hu : 256 * u ≤ s) :
    (∑ w ∈ allWords u, ‖refLawDft s (3^(ones w)*(a:ResidueGroup s))‖) < (2:ℝ)^u*M := by
  have hz (w : BWord) (hw : w ∈ allWords u) : (ones w:ℝ)+(↑(2:ℕ):ℝ)+0.996*s ≤ s := by
    have he := (ones_le_length w).trans_eq (mem_allWords.mp hw)
    have h1 : (256:ℝ)*ones w ≤ s := by exact_mod_cast ((Nat.mul_le_mul_left 256 he).trans hu)
    have h2 : (2:ℝ)^18 < s := by exact_mod_cast hs
    push_cast; linarith
  have h0 : (0.981:ℝ) ≤ 0.995*0.996^A := by interval_cases A <;> norm_num
  have h3 := (short_discount ha hb).trans (mul_le_mul_of_nonneg_right h0 (by positivity))
  apply (weighted hp (by omega) hm (by norm_num) hi hz h3).trans_lt
  exact mul_lt_mul_of_pos_right (mul_lt_of_lt_one_left (by positivity) (by norm_num)) hm

private theorem long_drop {s A u : ℕ} {a : ℤ} {M : ℝ}
    (hp : Peak s A M) (hA : 1 ≤ A) (hA' : A ≤ 3) (hs : 2 ^ (8 + 10 * A) < s)
    (hm : 0 < M) (ht : 1 ≤ ((s : ℝ) / 2 ^ 18) ^ 3 * M)
    (ha : Odd a) (hb : 2 ^ (u + 1) * |a| ≤ (3 : ℤ) ^ s) (hi : IsUnit (a : ResidueGroup s))
    (hu : s < 256 * u) (hu' : 5 * u ≤ 8 * s) :
    (∑ w ∈ allWords u, ‖refLawDft s (3^(ones w)*(a:ResidueGroup s))‖) < (2:ℝ)^u*M := by
  obtain ⟨h,v,c,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := cases_long hA hA' hs hu hu'
  have hc : 0 < c := by linarith
  have hs' : 2^18 < s := lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega)) hs
  have he0 : 0 ≤ 0.9*c^A := by positivity
  have hW := long_discount ha hb (by omega) h7 h1 h2 h5 he0 h6
  have hε : 0.9*c^A+1/100000 ≤ 0.95*c^A := by
    have hlow := (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.18) h3 3).trans
      (pow_le_pow_of_le_one hc.le h4 hA')
    linarith only [hlow]
  have hz (w : BWord) (hw : w ∈ (allWords u).filter (fun w => ones w ≤ v)) :
      (ones w:ℝ)+h+c*s ≤ s := by
    have hl : (ones w:ℝ) ≤ v := by exact_mod_cast (mem_filter.mp hw).2
    linarith only [hl,h8]
  have good := weighted hp (by omega) hm hc hi hz
    (hW.trans (mul_le_mul_of_nonneg_right hε (by positivity)))
  let f (w : BWord) := ‖refLawDft s (3^(ones w)*(a:ResidueGroup s))‖
  let B := (allWords u).filter (fun w => v < ones w)
  have bad : ∑ w ∈ B, f w ≤ (2:ℝ)^u/64*M := by
    calc
      _ ≤ ∑ _ ∈ B, 1 := sum_le_sum (fun w _ => norm_refLawDft_le_one s _)
      _ = (B.card:ℝ) := by simp
      _ ≤ (B.card:ℝ)*(((s:ℝ)/2^18)^3*M) :=
        le_mul_of_one_le_right (by positivity) ht
      _ ≤ _ := by rw [← _root_.mul_assoc]; exact mul_le_mul_of_nonneg_right h9 hm.le
  change ∑ w ∈ allWords u, f w < _
  rw [← sum_filter_add_sum_filter_not (allWords u) (fun w => ones w ≤ v) f]
  simp only [not_le]
  exact (add_le_add good bad).trans_lt
    (by nlinarith only [mul_pos (pow_pos (by norm_num : (0 : ℝ) < 2) u) hm])

theorem discount {s A : ℕ} {x : ResidueGroup s} (hx : IsUnit x)
    (hA : 1 ≤ A) (hA' : A ≤ 3) (hs : 2 ^ (8 + 10 * A) < s)
    (hp : Peak s A ‖refLawDft s x‖) (ht : 1 ≤ ((s : ℝ) / 2 ^ 18) ^ 3 * ‖refLawDft s x‖) :
    False := by
  have hs' : 2^18 < s := lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega)) hs
  have hm : 0 < ‖refLawDft s x‖ := by
    by_contra! h
    have he := le_antisymm h (norm_nonneg _)
    rw [he] at ht
    norm_num at ht
  obtain ⟨u,a,ha,hb,hu,hi,he⟩ := center (by omega) x hx
  have hL := skip s u (a:ResidueGroup s)
  rw [←he] at hL
  rcases le_or_gt (256*u) s with h|h
  · exact (short_drop hp hs' hm hA' ha hb hi h).not_ge hL
  · exact (long_drop hp hA hA' hs hm ht ha hb hi h hu).not_ge hL

end CollatzLocal.Binary
end
