module

public import Level.Five.TelescopeDefs
public import Level.Five.IntervalProduct
import Level.Five.LiftFiber
import Mathlib.Data.Fintype.BigOperators

/-!
# Conditioning a four-letter step on the low ternary digits

The coordinate v + 81 x is a bijection on representatives. A scaled
interval of length 81 L has a quotient part that preserves v. The
entropy gain from that part is exactly the average conditional gain,
and adding the independent remainder cannot lower entropy.
-/

@[expose] public section

namespace FourRoute.Sweep

open Finset Real
open Route (P)

/-- Encode the low four trits and the remaining cyclic coordinate. -/
noncomputable def pack {n : ℕ} (v : Fin 81) (x : ZMod (P n)) : ZMod (P (n + 4)) :=
  ((v.val + 81 * x.val : ℕ) : ZMod (P (n + 4)))

theorem pack_val {n : ℕ} (hn : 1 ≤ n) (v : Fin 81) (x : ZMod (P n)) :
    (pack v x).val = v.val + 81 * x.val := by
  refine ZMod.val_natCast_of_lt ?_
  rw [show P (n + 4) = 81 * P n from FourRoute.P_next hn]
  have := x.val_lt
  have := v.isLt
  omega

private theorem sum_pack {n : ℕ} (hn : 1 ≤ n) (f : ZMod (P (n + 4)) → ℝ) :
    (∑ z, f z) = ∑ v : Fin 81, ∑ x : ZMod (P n), f (pack v x) := by
  suffices h : (∑ z : Fin 81 × ZMod (P n), f (pack z.1 z.2)) = ∑ z, f z by
    rw [Fintype.sum_prod_type] at h
    exact h.symm
  refine sum_bij (fun z _ => pack z.1 z.2) (fun _ _ => mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro i _ j _ he
    have hv := congrArg ZMod.val he
    rw [pack_val hn, pack_val hn] at hv
    apply Prod.ext
    · apply Fin.ext
      omega
    · apply ZMod.val_injective
      omega
  · intro z _
    have hz : z.val < 81 * P n := z.val_lt.trans_eq (FourRoute.P_next hn)
    refine ⟨(⟨z.val % 81, by omega⟩, ((z.val / 81 : ℕ) : ZMod (P n))), mem_univ _, ?_⟩
    apply ZMod.val_injective
    rw [pack_val hn]
    change z.val % 81 + 81 * ((z.val / 81 : ℕ) : ZMod (P n)).val = z.val
    rw [ZMod.val_natCast_of_lt (show z.val / 81 < P n by omega)]
    exact Nat.mod_add_div _ _

private theorem inv_step (n : ℕ) :
    (2 : ZMod (P n)) ^ 166 * ((2 : ZMod (P n)) ^ 166)⁻¹ = 1 := by
  have hc : Nat.Coprime 2 (P n) := by
    unfold P
    exact Nat.Coprime.pow_right _ (by norm_num)
  have hu : IsUnit (2 : ZMod (P n)) := by
    simpa using (ZMod.isUnit_iff_coprime 2 (P n)).2 hc
  exact ZMod.mul_inv_of_unit _ (hu.pow _)

/-- Division by 2^166 commutes with lowering precision. -/
private theorem step_val {n : ℕ} (hn : 1 ≤ n) :
    ((((2 : ZMod (P (n + 4))) ^ 166)⁻¹).val : ZMod (P n)) =
      ((2 : ZMod (P n)) ^ 166)⁻¹ := by
  have hd : P n ∣ P (n + 4) := by
    rw [FourRoute.P_next hn]
    exact dvd_mul_left _ _
  let f := ZMod.castHom hd (ZMod (P n))
  have hf := congrArg f (inv_step (n + 4))
  rw [map_mul, map_pow, map_ofNat, map_one] at hf
  rw [ZMod.natCast_val]
  exact (FourRoute.scale_bijective n 166).1 (hf.trans (inv_step n).symm)

private theorem pack_sub {n : ℕ} (hn : 1 ≤ n) (v : Fin 81)
    (x : ZMod (P n)) (i : ℕ) :
    pack v (x - i • ((2 : ZMod (P n)) ^ 166)⁻¹) =
      pack v x - i • ((81 : ℕ) • ((2 : ZMod (P (n + 4))) ^ 166)⁻¹) := by
  let y := x - i • ((2 : ZMod (P n)) ^ 166)⁻¹
  let b := ((2 : ZMod (P (n + 4))) ^ 166)⁻¹
  have hb : (b.val : ZMod (P n)) = ((2 : ZMod (P n)) ^ 166)⁻¹ := step_val hn
  have he : ((y.val + i * b.val : ℕ) : ZMod (P n)) = (x.val : ZMod (P n)) := by
    rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, hb]
    rw [← nsmul_eq_mul]
    exact sub_add_cancel _ _
  have hm : v.val + 81 * (y.val + i * b.val) ≡ v.val + 81 * x.val [MOD P (n + 4)] := by
    have hh := (((ZMod.natCast_eq_natCast_iff _ _ _).mp he).mul_left' 81).add_left v.val
    exact hh.of_dvd (show P (n + 4) = 81 * P n from FourRoute.P_next hn).dvd
  rw [← ZMod.natCast_eq_natCast_iff] at hm
  change pack v y = pack v x - i • ((81 : ℕ) • b)
  rw [eq_sub_iff_add_eq]
  simp only [pack, nsmul_eq_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
    ZMod.natCast_zmod_val] at hm ⊢
  linear_combination hm

private theorem ent_parts {n : ℕ} (hn : 1 ≤ n)
    {p : ZMod (P (n + 4)) → ℝ} {w : Fin 81 → ℝ} {A : Fin 81 → ZMod (P n) → ℝ}
    (hs : ∀ v, ∑ x, A v x = 1) (he : ∀ v x, p (pack v x) = w v * A v x) :
    ent p = ent w + ∑ v, w v * ent (A v) := by
  unfold ent
  rw [sum_pack hn (fun z => negMulLog (p z)), ← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  simp_rw [he]
  have h := ent_scale (w v) (A v)
  rw [hs, one_mul] at h
  exact h

private theorem noise_parts {n L : ℕ} (hn : 1 ≤ n) (hL : 0 < L)
    {p : ZMod (P (n + 4)) → ℝ} {w : Fin 81 → ℝ} {A : Fin 81 → ZMod (P n) → ℝ}
    (hp : ∀ z, 0 ≤ p z) (hs : ∀ v, ∑ x, A v x = 1)
    (he : ∀ v x, p (pack v x) = w v * A v x) :
    (∑ v, w v * noise (A v) L) ≤ noise p (81 * L) := by
  let b := ((2 : ZMod (P (n + 4))) ^ 166)⁻¹
  let c := ((2 : ZMod (P n)) ^ 166)⁻¹
  let q := convolve p (interval ((81 : ℕ) • b) L)
  let B (v : Fin 81) := convolve (A v) (interval c L)
  have hsB (v : Fin 81) : ∑ x, B v x = 1 := by
    rw [show B v = convolve (A v) (interval c L) from rfl,
      sum_convolve, hs v, sum_interval c hL, one_mul]
  have heB (v : Fin 81) (x : ZMod (P n)) : q (pack v x) = w v * B v x := by
    unfold q B b c
    rw [convolve_interval, convolve_interval, mul_left_comm (w v)]
    apply congrArg ((L : ℝ)⁻¹ * ·)
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← pack_sub hn v x i, he]
  have heq := ent_parts hn hsB heB
  have hep := ent_parts hn hs he
  have hq : ∀ z, 0 ≤ q z := convolve_nonneg hp (interval_nonneg _ _)
  have hg := ent_convolve_interval_ge hq b (by decide : 0 < 81)
  rw [heq] at hg
  unfold noise
  rw [convolve_interval_mul_swap, hep]
  simp_rw [mul_sub, sum_sub_distrib]
  change (∑ v, w v * ent (B v)) - (∑ v, w v * ent (A v)) ≤
    ent (convolve q (interval b 81)) - (ent w + ∑ v, w v * ent (A v))
  linarith only [hg]

/-- Disintegrate a probability law over the 81 low coordinates. An empty
slice uses a point mass at zero, so every conditional law is normalized.
The same disintegration controls the entropy gain for every interval length. -/
theorem split_law {n : ℕ} (hn : 1 ≤ n) {p : ZMod (P (n + 4)) → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1) :
    ∃ (w : Fin 81 → ℝ) (A : Fin 81 → ZMod (P n) → ℝ),
      (∀ v, 0 ≤ w v) ∧ (∑ v, w v = 1) ∧
      (∀ v x, 0 ≤ A v x) ∧ (∀ v, ∑ x, A v x = 1) ∧
      (∀ v x, p (pack v x) = w v * A v x) ∧
      (∀ v x, 0 < w v → 0 < A v x → 0 < p (pack v x)) ∧
      ent p ≤ log 81 + (∑ v, w v * ent (A v)) ∧
      ∀ {L : ℕ}, 0 < L → (∑ v, w v * noise (A v) L) ≤ noise p (81 * L) := by
  classical
  let w (v : Fin 81) := ∑ x : ZMod (P n), p (pack v x)
  let A (v : Fin 81) (x : ZMod (P n)) :=
    if w v = 0 then (if x = 0 then (1 : ℝ) else 0) else p (pack v x) / w v
  have hw (v : Fin 81) : 0 ≤ w v := sum_nonneg fun _ _ => hp _
  have hws : ∑ v, w v = 1 := (sum_pack hn p).symm.trans hs
  have ha (v : Fin 81) (x : ZMod (P n)) : 0 ≤ A v x := by
    unfold A
    split
    · split <;> norm_num
    exact div_nonneg (hp _) (hw v)
  have he (v : Fin 81) (x : ZMod (P n)) : p (pack v x) = w v * A v x := by
    by_cases hz : w v = 0
    · have hle : p (pack v x) ≤ w v := single_le_sum
        (f := fun y => p (pack v y)) (fun _ _ => hp _) (mem_univ x)
      rw [hz, zero_mul]
      exact le_antisymm (hle.trans_eq hz) (hp _)
    · unfold A
      rw [ite_eq_right hz, mul_div_cancel₀ _ hz]
  have has (v : Fin 81) : ∑ x, A v x = 1 := by
    by_cases hz : w v = 0
    · simp [A, hz]
    · apply mul_left_cancel₀ hz
      rw [mul_sum, mul_one]
      exact sum_congr rfl fun x _ => (he v x).symm
  refine ⟨w, A, hw, hws, ha, has, he, ?_, ?_, fun hL => noise_parts hn hL hp has he⟩
  · intro v x hv hx
    rw [he]
    exact mul_pos hv hx
  · have h := ent_le_log_card w hw hws
    rw [Fintype.card_fin] at h
    have hl : ent w ≤ log 81 := by simpa using h
    rw [ent_parts hn has he]
    exact add_le_add_left hl _

end FourRoute.Sweep
end
