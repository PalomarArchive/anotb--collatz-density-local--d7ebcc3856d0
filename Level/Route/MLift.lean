module

public import Level.Route.MDefs

/-! # Comparing the binary lifts with uniform residue density -/

@[expose] public section

namespace Route.Moment

open Finset

/-- Twenty-five groups already pay for a factor of a thousand.
Each further group can only improve the ratio. -/
private lemma many_periods {n : ℕ} (hn : Window n) :
    1000 * P n ≤ 2 ^ bits n := by
  have hn' := hn.1
  norm_num at hn'
  have hw : 25 ≤ w n := by unfold w; omega
  have he : n - 1 ≤ 151 * w n := by unfold w; omega
  have hb : bits n = 240 * w n := by unfold bits width; omega
  have hp : (3 : ℕ) ^ 151 ≤ 2 ^ 240 := by norm_num
  have h25 : 1000 * ((3 : ℕ) ^ 151) ^ 25 ≤ (2 ^ 240) ^ 25 := by norm_num
  calc
    1000 * P n ≤ 1000 * 3 ^ (151 * w n) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) he)
    _ = 1000 * (3 ^ 151) ^ w n := by rw [pow_mul]
    _ ≤ (2 ^ 240) ^ w n := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hw
      rw [hk, pow_add, pow_add, ← mul_assoc]
      exact Nat.mul_le_mul h25 (Nat.pow_le_pow_left hp k)
    _ = 2 ^ bits n := by rw [hb, pow_mul]

/-- In one full period, multiplication by minus two preserves cardinalities. -/
private lemma one_period (n : ℕ) (A : Finset (ZMod (P n))) :
    ((range (P n)).filter fun x => pt n x ∈ A).card = A.card := by
  have h2 : IsUnit (2 : ZMod (P n)) := by
    have hc : Nat.Coprime 2 (P n) := by
      unfold P
      exact Nat.Coprime.pow_right _ (by norm_num)
    simpa using (ZMod.isUnit_iff_coprime 2 (P n)).2 hc
  have hb := IsUnit.isUnit_iff_mulLeft_bijective.mp h2.neg
  refine card_bij (fun x _ => pt n x) (fun x hx => (mem_filter.mp hx).2) ?_ ?_
  · intro x hx y hy hxy
    have hc : (x : ZMod (P n)) = (y : ZMod (P n)) := hb.1 hxy
    have hv := congrArg ZMod.val hc
    rwa [ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp hx).1),
      ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp hy).1)] at hv
  · intro z hz
    obtain ⟨v, hv⟩ := hb.2 z
    have hpt : pt n v.val = z := by
      unfold pt
      rw [ZMod.natCast_zmod_val]
      exact hv
    exact ⟨v.val, mem_filter.mpr ⟨mem_range.mpr v.val_lt, hpt.symm ▸ hz⟩, hpt⟩

private lemma whole_periods (n : ℕ) (A : Finset (ZMod (P n))) (k : ℕ) :
    ((range (k * P n)).filter fun x => pt n x ∈ A).card = k * A.card := by
  have h := one_period n A
  rw [card_filter] at h ⊢
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, sum_range_add, ih, Nat.succ_mul]
    refine congrArg (k * A.card + ·) ?_
    let f : ZMod (P n) → ℕ := fun u => if u ∈ A then 1 else 0
    calc
      ∑ i ∈ range (P n), f (pt n (k * P n + i)) =
          ∑ i ∈ range (P n), f (pt n i) := by
        refine sum_congr rfl fun i _ => congrArg f ?_
        simp only [pt, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add]
      _ = A.card := h

/-- Bracket the binary interval by the adjacent whole numbers of periods. -/
private lemma lift_count (n : ℕ) (A : Finset (ZMod (P n))) (D : ℕ)
    (hD : 1000 * P n ≤ D) :
    let c := ((range D).filter fun x => pt n x ∈ A).card
    999 * A.card * D ≤ c * (1000 * P n) ∧
      c * (1000 * P n) ≤ 1001 * A.card * D := by
  intro c
  let k := D / P n
  have hk : k * P n ≤ D := Nat.div_mul_le_self _ _
  have hs : D ≤ (k + 1) * P n := by
    have hm := Nat.mod_lt D (NeZero.pos (P n))
    have he : k * P n + D % P n = D := Nat.div_add_mod' _ _
    rw [Nat.add_mul, one_mul]
    omega
  have hlow : k * A.card ≤ c := by
    rw [← whole_periods n A k]
    exact card_le_card (filter_subset_filter _ (range_mono hk))
  have hhigh : c ≤ (k + 1) * A.card := by
    rw [← whole_periods n A (k + 1)]
    exact card_le_card (filter_subset_filter _ (range_mono hs))
  have hl : 999 * D ≤ 1000 * (k * P n) := by
    rw [Nat.add_mul, one_mul] at hs
    omega
  have hu : 1000 * ((k + 1) * P n) ≤ 1001 * D := by
    rw [Nat.add_mul, one_mul]
    omega
  constructor
  · calc
      999 * A.card * D = 999 * D * A.card := by ring
      _ ≤ 1000 * (k * P n) * A.card := Nat.mul_le_mul_right _ hl
      _ = k * A.card * (1000 * P n) := by ring
      _ ≤ c * (1000 * P n) := Nat.mul_le_mul_right _ hlow
  · calc
      c * (1000 * P n) ≤ (k + 1) * A.card * (1000 * P n) := Nat.mul_le_mul_right _ hhigh
      _ = 1000 * ((k + 1) * P n) * A.card := by ring
      _ ≤ 1001 * D * A.card := Nat.mul_le_mul_right _ hu
      _ = 1001 * A.card * D := by ring

theorem liftBounds : LiftBounds := by
  intro n hn A
  obtain ⟨hl, hu⟩ := lift_count n A (2 ^ bits n) (many_periods hn)
  have hp : (0 : ℝ) < P n := by unfold P; positivity
  unfold volume lifts
  constructor
  · rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast hl
  · rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast hu

end Route.Moment
