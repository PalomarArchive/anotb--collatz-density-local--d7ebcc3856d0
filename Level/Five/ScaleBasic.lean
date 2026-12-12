module

public import Level.Five.Channel
public import Level.Five.Block

/-!
# Input and output laws within one low-digit class

At a fixed value of the four discarded ternary digits, duration D
first permutes the high coordinate by multiplication by 2^D. The
admissible transitions then add one of the shifts ending in digit 1.
-/

@[expose] public section
namespace FourRoute.Sweep

open Route (P)

theorem two_unit (n : ℕ) : IsUnit (2 : ZMod (P n)) := by
  have hc : Nat.Coprime 2 (P n) := Nat.Coprime.pow_right _ (by norm_num)
  simpa using (ZMod.isUnit_iff_coprime 2 (P n)).2 hc

/-- The linear part of a duration-D block, before choosing a translation. -/
noncomputable def scaleEquiv (n D : ℕ) : ZMod (P n) ≃ ZMod (P n) where
  toFun x := 2 ^ D * x
  invFun x := ((2 : ZMod (P n)) ^ D)⁻¹ * x
  left_inv x := by
    simp only [← mul_assoc, ZMod.inv_mul_of_unit _ ((two_unit n).pow D), one_mul]
  right_inv x := by
    simp only [← mul_assoc, ZMod.mul_inv_of_unit _ ((two_unit n).pow D), one_mul]

theorem scaleEquiv_apply (n D : ℕ) (x : ZMod (P n)) : scaleEquiv n D x = 2 ^ D * x :=
  rfl

theorem scaleEquiv_symm_apply (n D : ℕ) (x : ZMod (P n)) :
    (scaleEquiv n D).symm x = ((2 : ZMod (P n)) ^ D)⁻¹ * x :=
  rfl

noncomputable def scaled (n D : ℕ) (p : ZMod (P n) → ℝ) : ZMod (P n) → ℝ :=
  p ∘ (scaleEquiv n D).symm

theorem scaled_apply (n D : ℕ) (p : ZMod (P n) → ℝ) (y : ZMod (P n)) :
    scaled n D p y = p (((2 : ZMod (P n)) ^ D)⁻¹ * y) :=
  rfl

theorem scaled_mul (n D : ℕ) (p : ZMod (P n) → ℝ) (x : ZMod (P n)) :
    scaled n D p (2 ^ D * x) = p x :=
  congrArg p ((scaleEquiv n D).symm_apply_apply x)

theorem scaled_nonneg {n : ℕ} (D : ℕ) {p : ZMod (P n) → ℝ} (hp : ∀ x, 0 ≤ p x)
    (y : ZMod (P n)) : 0 ≤ scaled n D p y :=
  hp _

theorem sum_scaled (n D : ℕ) (p : ZMod (P n) → ℝ) :
    ∑ x, scaled n D p x = ∑ x, p x :=
  Equiv.sum_comp (scaleEquiv n D).symm p

theorem ent_scaled (n D : ℕ) (p : ZMod (P n) → ℝ) :
    ent (scaled n D p) = ent p :=
  ent_reindex (scaleEquiv n D).symm p

theorem scaled_scaled (n D h : ℕ) (p : ZMod (P n) → ℝ) :
    scaled n h (scaled n D p) = scaled n (D + h) p := by
  funext x
  obtain ⟨y, rfl⟩ := (scaleEquiv n (D + h)).surjective x
  rw [scaleEquiv_apply, scaled_mul, Nat.add_comm, pow_add, mul_assoc, scaled_mul, scaled_mul]

/-- Conditional gain at duration i times 166 and fixed input prefix z. -/
noncomputable def cap (n : ℕ) (z : ℤ) (p : ZMod (P n) → ℝ) (i : ℕ) : ℝ :=
  capacity (shifts n (i * 166) z 1) (scaled n (i * 166) p)

variable {n i : ℕ} {z : ℤ} {p : ZMod (P n) → ℝ}

theorem cap_nonempty (n : ℕ) (hz : ¬ (3 : ℤ) ∣ z) (hi : 2 ≤ i) :
    (shifts n (i * 166) z 1).Nonempty :=
  shifts_nonempty n (by omega) hz 1

/-- A maximizing transition is supported on valid blocks. The gain can be
measured against the original law because the initial scaling is invertible. -/
theorem exists_cap (hz : ¬ (3 : ℤ) ∣ z) (hp : ∀ x, 0 ≤ p x) (hi : 2 ≤ i) :
    ∃ q A, Transport (fun x y => y - x ∈ shifts n (i * 166) z 1) (scaled n (i * 166) p) q A ∧
      EntOptimal (fun x y => y - x ∈ shifts n (i * 166) z 1) (scaled n (i * 166) p) q ∧
      ent q = ent p + cap n z p i := by
  obtain ⟨q, A, ht, ho, he⟩ := exists_capacity (cap_nonempty n hz hi) (scaled_nonneg _ hp)
  refine ⟨q, A, ht, ho, ?_⟩
  rw [cap, he, ent_scaled, add_sub_cancel]

end FourRoute.Sweep
end
