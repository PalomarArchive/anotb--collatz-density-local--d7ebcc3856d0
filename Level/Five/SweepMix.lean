module

public import Level.Five.SweepLaw
public import Level.Five.Scale
public import Level.Five.Split
public import Level.Five.Telescope
public import Level.Five.SweepChoice

/-!
# Passing from conditional laws to a common block length

Average the gains over all 81 digit prefixes before selecting the length.
The same length is then used by every maximizing transport.
-/

@[expose] public section
namespace FourRoute.Sweep
open Finset Real
open Route (P)

variable {n : ℕ} {w : Fin 81 → ℝ} {z : Fin 81 → ℤ}
    {A B : Fin 81 → ZMod (P n) → ℝ}

noncomputable def gains (w : Fin 81 → ℝ) (z : Fin 81 → ℤ)
    (A : Fin 81 → ZMod (P n) → ℝ) (i : ℕ) : ℝ :=
  ∑ v, w v * cap n (z v) (A v) i

theorem choose_length (hw : ∀ v, 0 ≤ w v) (hws : ∑ v, w v = 1)
    (hz : ∀ v, ¬ (3 : ℤ) ∣ z v)
    (ha : ∀ v x, 0 ≤ A v x) (has : ∀ v, ∑ x, A v x = 1) :
    ∃ j, 5 ≤ j ∧ j ≤ 18 ∧ (∑ i ∈ Icc 2 (j + 1), gains w z A i) ≤
      16 / 3 * gains w z A j + 0.000001 := by
  apply choose_index
  · intro i hi
    obtain ⟨hil, hiu⟩ := mem_Icc.mp hi
    exact sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (cap_mono (hz v) (ha v) hil hiu) (hw v)
  · intro i hi
    exact sum_nonneg fun v _ =>
      mul_nonneg (hw v) (cap_nonneg (hz v) (ha v) (mem_Icc.mp hi).1)
  · have h (v : Fin 81) : cap n (z v) (A v) 19 ≤ 4 * log (19 * 166) := by
      simpa only [Nat.cast_ofNat] using cap_le (hz v) (ha v) (has v) (by decide : 2 ≤ 19)
    refine (sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (h v) (hw v)).trans_eq ?_
    rw [← sum_mul, hws, one_mul]

theorem mix_deficit {j : ℕ} {p : ZMod (P (n + 4)) → ℝ} (hn : 1 ≤ n)
    (hw : ∀ v, 0 ≤ w v) (hws : ∑ v, w v = 1) (hb : ∀ v x, 0 ≤ B v x)
    (ha : ent p ≤ log 81 + (∑ v, w v * ent (A v)))
    (he : ∀ v, ent (B v) = ent (A v) + cap n (z v) (A v) j) :
    deficit (mix w B) + gains w z A j ≤ deficit p := by
  have h := ent_mix_ge hw hws hb
  simp_rw [he, mul_add, sum_add_distrib] at h
  unfold deficit gains
  have hk : P (n + 4) = 81 * P n := P_next hn
  have hlog : log (P (n + 4)) = log 81 + log (P n) := by
    rw [hk, Nat.cast_mul, Nat.cast_ofNat, log_mul (by norm_num) (by unfold P; positivity)]
  rw [hlog]
  linarith only [ha, h]

private theorem total_noise (j : ℕ) (w : Fin 81 → ℝ) (z : Fin 81 → ℤ)
    (A : Fin 81 → ZMod (P n) → ℝ) :
    (∑ v, w v * (125 / 12 * ∑ i ∈ Icc 2 (j + 1), cap n (z v) (A v) i)) =
      125 / 12 * ∑ i ∈ Icc 2 (j + 1), gains w z A i := by
  unfold gains
  rw [sum_comm (s := Icc 2 (j + 1)), mul_sum]
  exact sum_congr rfl fun v _ => by rw [← mul_sum]; ring

theorem mix_noise {j M : ℕ} {p : ZMod (P (n + 4)) → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1)
    (hM : 2 ^ 300 ≤ M) (hw : ∀ v, 0 ≤ w v) (hws : ∑ v, w v = 1)
    (hb : ∀ v x, 0 ≤ B v x)
    (ha : (∑ v, w v * noise (A v) (M / 81)) ≤ noise p (81 * (M / 81)))
    (hb' : ∀ v, noise (B v) (2 ^ (j * 166) * (M / 81)) ≤ noise (A v) (M / 81) +
      125 / 12 * (∑ i ∈ Icc 2 (j + 1), cap n (z v) (A v) i) + 0.000000019)
    (hj : (∑ i ∈ Icc 2 (j + 1), gains w z A i) ≤ 16 / 3 * gains w z A j + 0.000001) :
    noise (mix w B) (2 ^ (j * 166) * (M / 81)) ≤
      noise p M + 500 / 9 * gains w z A j + 0.000011 := by
  have hl : 0 < M / 81 := by omega
  have hg : noise (mix w B) (2 ^ (j * 166) * (M / 81)) ≤
      ∑ v, w v * noise (B v) (2 ^ (j * 166) * (M / 81)) :=
    convolve_gain_mix (interval_nonneg _ _) (sum_interval _ (by positivity)) hw hb
  have h := hg.trans (sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hb' v) (hw v))
  simp only [mul_add, sum_add_distrib] at h
  rw [total_noise j w z A, ← sum_mul, hws, one_mul] at h
  have h' := index_budget (y := noise (mix w B) (2 ^ (j * 166) * (M / 81)) - noise p M)
    hj (by linarith only [h, ha, noise_round hp hs hM])
  linarith only [h']

end FourRoute.Sweep
end
