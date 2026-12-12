module

public import Level.Five.EntryPriceWindow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rounding the two comparison charges upwards

Each integral is rounded separately. The coefficient of the square
root is certified by a square test after summing these upper bounds.
The three additive costs use independent upward rounding.
-/

@[expose] public section

namespace CollatzLocal.Five.Entry

def W : ℕ := 1000000000000000000

noncomputable def scaled (n : ℕ) : ℝ := (n : ℝ) / W

theorem scaled_nonneg (n : ℕ) : 0 ≤ scaled n := by unfold scaled; positivity

theorem scaled_mono {a b : ℕ} (h : a ≤ b) : scaled a ≤ scaled b :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (Nat.cast_nonneg W)

theorem scaled_add (a b : ℕ) : scaled (a + b) = scaled a + scaled b := by
  rw [scaled, scaled, scaled, Nat.cast_add, add_div]

def up (a b : ℕ) : ℕ := (a + b - 1) / b

theorem le_up (a b : ℕ) (hb : 0 < b) : a ≤ b * up a b := by
  have hl := Nat.mod_lt (a + b - 1) hb
  have he := Nat.div_add_mod (a + b - 1) b
  unfold up
  omega

theorem frac_up (k n d : ℕ) (hd : 0 < d) :
    (k : ℝ) * n / d ≤ scaled (up (W * k * n) d) := by
  have hw : (0 : ℝ) < W := by norm_num [W]
  rw [scaled, div_le_div_iff₀ (by positivity) hw]
  rw [mul_comm _ (d : ℝ), mul_comm _ (W : ℝ), ← mul_assoc]
  exact_mod_cast le_up (W * k * n) d hd

def Band.charge (b : Band) : ℕ :=
  up (W * 1000 ^ 5 * (b.t ^ 4 - b.s ^ 4)) (4 * b.s ^ 4 * b.t ^ 4)

def total (bs : List Band) : ℕ := (bs.map Band.charge).sum

theorem Band.Valid.integral {x : Stage} {b : Band} (h : b.Valid x) :
    b.integral ≤ scaled b.charge := by
  obtain ⟨hs, hst⟩ := h.interval
  have ht := hs.trans hst
  have hw : (0 : ℝ) < W := by norm_num [W]
  have he : W * 1000 ^ 5 * (b.t ^ 4 - b.s ^ 4) ≤
      4 * b.s ^ 4 * b.t ^ 4 * b.charge := le_up _ _ (by positivity)
  have hc := (Nat.cast_le (α := ℝ)).mpr he
  push_cast [Nat.cast_sub (Nat.pow_le_pow_left hst.le 4)] at hc
  have hform : b.integral =
      1000 ^ 5 * ((b.t : ℝ) ^ 4 - (b.s : ℝ) ^ 4) / (4 * (b.s : ℝ) ^ 4 * (b.t : ℝ) ^ 4) := by
    unfold Band.integral
    field_simp
  rw [hform, scaled, div_le_div_iff₀ (by positivity) hw]
  convert hc using 1 <;> ring

theorem Bands.integral {x : Stage} {m : ℕ} {bs : List Band} (h : Bands x m bs) :
    (bs.map Band.integral).sum ≤ scaled (total bs) := by
  induction bs generalizing m with
  | nil => simp [total, scaled]
  | cons b bs ih =>
    obtain ⟨_, hb, hbs⟩ := h
    simp only [total, List.map_cons, List.sum_cons, scaled_add]
    exact add_le_add hb.integral (ih hbs)

/-- Both integer prices are in units of 10⁻¹⁸. -/
def Charges (x : Stage) (bs : List Band) (e f : ℕ) : Prop :=
  10000000000000 ^ 2 * x.K * (6716 + 7000 * x.c) * total bs ≤ 2616 * W * e ^ 2 ∧
  up (W * x.K * x.loss bs) (2 ^ x.c) +
    up (W * x.K * 5) (2 ^ (32 + x.j / 4)) + up (W * x.K * 1) (2 ^ 52) ≤ f

instance (x : Stage) (bs : List Band) (e f : ℕ) : Decidable (Charges x bs e f) := by
  unfold Charges
  infer_instance

theorem Charges.e {x : Stage} {bs : List Band} {e f : ℕ} (hc : Charges x bs e f)
    (hb : Bands x x.l bs) : √(x.eSq bs) ≤ scaled e := by
  refine Real.sqrt_le_iff.mpr ⟨scaled_nonneg e, ?_⟩
  unfold Stage.eSq
  refine (mul_le_mul_of_nonneg_left hb.integral (by positivity)).trans ?_
  have h := (Nat.cast_le (α := ℝ)).mpr hc.1
  unfold scaled
  unfold W at h ⊢
  push_cast at h ⊢
  linarith only [h]

theorem Charges.f {x : Stage} {bs : List Band} {e f : ℕ} (hc : Charges x bs e f) :
    x.f bs ≤ scaled f := by
  have h₁ := frac_up x.K (x.loss bs) (2 ^ x.c) (by positivity)
  have h₂ := frac_up x.K 5 (2 ^ (32 + x.j / 4)) (by positivity)
  have h₃ := frac_up x.K 1 (2 ^ 52) (by positivity)
  refine le_trans ?_ (scaled_mono hc.2)
  rw [scaled_add, scaled_add]
  refine le_trans ?_ (add_le_add (add_le_add h₁ h₂) h₃)
  unfold Stage.f
  push_cast
  exact le_of_eq (by ring)

end CollatzLocal.Five.Entry
end
