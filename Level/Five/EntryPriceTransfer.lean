module

public import Level.Five.EntryPriceCharge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Absolute and relative mass bounds

The two relative charges u and v are certified independently without
division. Completing the square handles the first step. Later steps
use both the previous lower mass and the previous lower ratio.
-/

@[expose] public section

namespace CollatzLocal.Five.Entry

private theorem ratio {A B C E F Q U V : ℝ} (hb : 0 ≤ B)
    (hcmp : B - C ≤ E * √A + F) (hu : E * √A ≤ U * B)
    (hv : F ≤ V * B) (hq : Q + U + V ≤ 1) : Q * B ≤ C := by
  linarith only [hcmp, hu, hv, mul_le_mul_of_nonneg_right hq hb]

private theorem first {A B C E F P Q U V : ℝ} (ha : 0 ≤ A)
    (hu : 0 ≤ U) (hv : 0 ≤ V) (hbase : 0.62 + 0.18 * A ≤ B)
    (hcmp : B - C ≤ E * √A + F) (hq : Q + U + V ≤ 1)
    (hp : E ^ 2 + 0.72 * (P + F) ≤ 0.72 * 0.62)
    (he : E ^ 2 ≤ 4 * 0.62 * 0.18 * U ^ 2) (hf : F ≤ 0.62 * V) :
    P ≤ C ∧ Q * B ≤ C := by
  have hb : 0.62 ≤ B := by linarith only [ha, hbase]
  have hb' : 0 ≤ B := by linarith only [hb]
  constructor
  · have hs := sq_nonneg (0.36 * √A - E)
    linarith only [hs, Real.sq_sqrt ha, hp, hcmp, hbase]
  have hquad : 4 * 0.62 * 0.18 * A ≤ B ^ 2 := by
    calc
      _ ≤ (0.62 + 0.18 * A) ^ 2 := by linarith only [sq_nonneg (0.62 - 0.18 * A)]
      _ ≤ B ^ 2 := pow_le_pow_left₀ (by positivity) hbase _
  apply ratio hb' hcmp _ _ hq
  · refine le_of_sq_le_sq ?_ (mul_nonneg hu hb')
    rw [mul_pow, Real.sq_sqrt ha, mul_pow]
    refine (mul_le_mul_of_nonneg_right he ha).trans ?_
    convert mul_le_mul_of_nonneg_left hquad (sq_nonneg U) using 1
    ring
  · rw [mul_comm]
    exact hf.trans (mul_le_mul_of_nonneg_right hb hv)

private theorem later {A B C E F P Q U V Y Z : ℝ}
    (ha : 0 ≤ A) (hy : 0 ≤ Y)
    (hu : 0 ≤ U) (hv : 0 ≤ V) (hq0 : 0 ≤ Q)
    (hY : Y ≤ B) (hZ : Z * A ≤ B)
    (hcmp : B - C ≤ E * √A + F) (hq : Q + U + V ≤ 1)
    (hp : P ≤ Y * Q) (he : E ^ 2 ≤ Z * Y * U ^ 2) (hf : F ≤ Y * V) :
    P ≤ C ∧ Q * B ≤ C := by
  have hb := hy.trans hY
  have hquad : Z * A * Y ≤ B ^ 2 := by
    rw [pow_two]
    exact mul_le_mul hZ hY hy hb
  have hratio : Q * B ≤ C := by
    apply ratio hb hcmp _ _ hq
    · refine le_of_sq_le_sq ?_ (mul_nonneg hu hb)
      rw [mul_pow, Real.sq_sqrt ha, mul_pow]
      refine (mul_le_mul_of_nonneg_right he ha).trans ?_
      convert mul_le_mul_of_nonneg_left hquad (sq_nonneg U) using 1
      ring
    · rw [mul_comm]
      exact hf.trans (mul_le_mul_of_nonneg_right hY hv)
  rw [mul_comm Y] at hp
  exact ⟨hp.trans ((mul_le_mul_of_nonneg_left hY hq0).trans hratio), hratio⟩

/-- At j the tracked lower bounds are for M (j+1) and its ratio to M j. -/
def Holds (M : ℕ → ℝ) (j y z : ℕ) : Prop :=
  0 ≤ M j ∧ scaled y ≤ M (j + 1) ∧ scaled z * M j ≤ M (j + 1)

def Gains (j y z e f p q u v : ℕ) : Prop :=
  146025977207493903 ≤ p ∧ 841702760682796532 ≤ q ∧ q + u + v ≤ W ∧
  if j = 0 then
    100 * e ^ 2 + 72 * W * (p + f) ≤ 72 * W * 620000000000000000 ∧
    10000 * e ^ 2 ≤ 4 * 62 * 18 * u ^ 2 ∧ 100 * f ≤ 62 * v
  else
    W * p ≤ y * q ∧ W ^ 2 * e ^ 2 ≤ z * y * u ^ 2 ∧ W * f ≤ y * v

instance (j y z e f p q u v : ℕ) : Decidable (Gains j y z e f p q u v) := by
  unfold Gains
  infer_instance

theorem Holds.initial {M : ℕ → ℝ} (h0 : 0 ≤ M 0) (h20 : 0.62 + 0.18 * M 0 ≤ M 1) :
    Holds M 0 0 0 := by
  have h1 : 0 ≤ M 1 := by linarith only [h0, h20]
  simpa only [Holds, scaled, Nat.cast_zero, zero_div, zero_mul] using
    (show 0 ≤ M 0 ∧ 0 ≤ M 1 ∧ 0 ≤ M 1 from ⟨h0, h1, h1⟩)

private theorem first_test {e f p u v : ℕ}
    (h : 100 * e ^ 2 + 72 * W * (p + f) ≤ 72 * W * 620000000000000000 ∧
      10000 * e ^ 2 ≤ 4 * 62 * 18 * u ^ 2 ∧ 100 * f ≤ 62 * v) :
    scaled e ^ 2 + 0.72 * (scaled p + scaled f) ≤ 0.72 * 0.62 ∧
    scaled e ^ 2 ≤ 4 * 0.62 * 0.18 * scaled u ^ 2 ∧ scaled f ≤ 0.62 * scaled v := by
  have hp := (Nat.cast_le (α := ℝ)).mpr h.1
  have he := (Nat.cast_le (α := ℝ)).mpr h.2.1
  have hf := (Nat.cast_le (α := ℝ)).mpr h.2.2
  unfold scaled
  unfold W at hp ⊢
  push_cast at hp he hf ⊢
  refine ⟨?_, ?_, ?_⟩
  · linarith only [hp]
  · linarith only [he]
  · linarith only [hf]

private theorem next_test {y z e f p q u v : ℕ}
    (h : W * p ≤ y * q ∧ W ^ 2 * e ^ 2 ≤ z * y * u ^ 2 ∧ W * f ≤ y * v) :
    scaled p ≤ scaled y * scaled q ∧
    scaled e ^ 2 ≤ scaled z * scaled y * scaled u ^ 2 ∧ scaled f ≤ scaled y * scaled v := by
  have hp := (Nat.cast_le (α := ℝ)).mpr h.1
  have he := (Nat.cast_le (α := ℝ)).mpr h.2.1
  have hf := (Nat.cast_le (α := ℝ)).mpr h.2.2
  unfold scaled
  unfold W at hp he hf ⊢
  push_cast at hp he hf ⊢
  refine ⟨?_, ?_, ?_⟩
  · linarith only [hp]
  · linarith only [he]
  · linarith only [hf]

theorem Holds.advance {M : ℕ → ℝ} {j y z e f p q u v : ℕ}
    (h : Holds M j y z) (h20 : 0.62 + 0.18 * M 0 ≤ M 1)
    (hcmp : M (j + 1) - M (j + 2) ≤ scaled e * √(M j) + scaled f)
    (hg : Gains j y z e f p q u v) : Holds M (j + 1) p q := by
  obtain ⟨_, _, htot, hg⟩ := hg
  have hq : scaled q + scaled u + scaled v ≤ 1 := by
    rw [← scaled_add, ← scaled_add]
    exact (scaled_mono htot).trans (by norm_num [scaled, W])
  refine ⟨(scaled_nonneg y).trans h.2.1, ?_⟩
  split at hg
  · subst j
    obtain ⟨hp, he, hf⟩ := first_test hg
    exact first h.1 (scaled_nonneg u) (scaled_nonneg v) h20 hcmp hq hp he hf
  · obtain ⟨hp, he, hf⟩ := next_test hg
    exact later h.1 (scaled_nonneg y) (scaled_nonneg u) (scaled_nonneg v)
      (scaled_nonneg q) h.2.1 h.2.2 hcmp hq hp he hf

/-- The checker keeps the full eighteen decimal places of both minima. -/
def Enough (M : ℕ → ℝ) (j : ℕ) : Prop :=
  scaled 146025977207493903 ≤ M (j + 2) ∧
  scaled 841702760682796532 * M (j + 1) ≤ M (j + 2)

theorem Gains.enough {M : ℕ → ℝ} {j y z e f p q u v : ℕ}
    (hg : Gains j y z e f p q u v) (h : Holds M (j + 1) p q) : Enough M j :=
  ⟨(scaled_mono hg.1).trans h.2.1,
    (mul_le_mul_of_nonneg_right (scaled_mono hg.2.1) h.1).trans h.2.2⟩

theorem Charges.comparison {M : ℕ → ℝ} {x : Stage} {bs : List Band} {e f : ℕ}
    (hc : Charges x bs e f) (h21 : EntryComparison M) (ha : x.At)
    (hv : x.Valid) (hb : Bands x x.l bs) :
    M (x.j + 1) - M (x.j + 2) ≤ scaled e * √(M x.j) + scaled f := by
  refine le_trans (le_abs_self _) ?_
  rw [abs_sub_comm]
  exact (h21 x bs ha hv hb).trans
    (add_le_add (mul_le_mul_of_nonneg_right (hc.e hb) (Real.sqrt_nonneg _)) hc.f)

end CollatzLocal.Five.Entry
end
