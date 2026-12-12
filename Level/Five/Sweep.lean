module

public import Level.Five.SweepMix
public import Level.Five.Lift

/-!
# From block laws to a prescribed set of residues

A positive output mass comes from a positive entry of a conditional
transport. Its input is a failure, so the shifted class must also be
a failure. This is the support condition needed throughout a sweep.
-/

@[expose] public section
namespace FourRoute.Sweep
open Finset Real
open Route (P)

private theorem pos_of_sum {α : Type*} [Fintype α] {f : α → ℝ}
    (h : 0 < ∑ x, f x) : ∃ x, 0 < f x := by
  by_contra! he
  exact h.not_ge (sum_nonpos fun x _ => he x)

private theorem mix_support {n q D e : ℕ} {G : ℕ → Prop} (hn : q < n)
    (he : D ≤ e) {y : ℤ} {w : Fin 81 → ℝ}
    {p : ZMod (P (n + 4)) → ℝ} {A B : Fin 81 → ZMod (P n) → ℝ}
    {T : Fin 81 → ZMod (P n) → ZMod (P n) → ℝ}
    (hw : ∀ v, 0 ≤ w v) (z : Fin 81 → ℤ) (hz : ∀ v, ¬ (3 : ℤ) ∣ z v)
    (hz' : ∀ v, z v = y + 3 * (v.val : ℤ))
    (hp : ∀ x, 0 < p x → ¬ Can q G (n + 4) e (y + 3 * (x.val : ℤ)))
    (hs : ∀ v x, 0 < w v → 0 < A v x → 0 < p (pack v x))
    (ht : ∀ v, Transport (fun a b => b - a ∈ shifts n D (z v) 1)
      (scaled n D (A v)) (B v) (T v)) (b : ZMod (P n)) (hb : 0 < mix w B b) :
    ¬ Can q G n (e - D) (1 + 3 * (b.val : ℤ)) := by
  obtain ⟨v, hv⟩ := pos_of_sum (f := fun v => w v * B v b) hb
  have hwv := pos_of_mul_pos_left hv ((ht v).output_nonneg b)
  have hB := pos_of_mul_pos_right hv (hw v)
  rw [← (ht v).col b] at hB
  obtain ⟨a, ha⟩ := pos_of_sum hB
  let x := (scaleEquiv n D).symm a
  have hx : 0 < A v x := ha.trans_le ((ht v).le_row a b)
  have hax : (2 : ZMod (P n)) ^ D * x = a := (scaleEquiv n D).apply_symm_apply a
  intro hc
  have hl := can_link hn G (e - D) D (z v) 1 (hz v) (by norm_num) x (b - a)
    ((ht v).positive_edge ha)
  rw [hax, show a + (b - a) = b by ring, Nat.sub_add_cancel he] at hl
  apply hp _ (hs v x hwv hx)
  rw [pack_val (by omega)]
  have hcoord : y + 3 * ((↑(v.val + 81 * x.val : ℕ)) : ℤ) =
      z v + Q * (x.val : ℤ) := by rw [hz', Q]; push_cast; ring
  rw [hcoord]
  exact hl hc

/-- Entropy gain and control of the auxiliary noise for a single
active block, with one duration selected from the whole input law. -/
theorem laws_extend (q : ℕ) (G : ℕ → Prop) : Extend (Laws q G) q := by
  classical
  intro n e M u f hq hn he hM h
  obtain ⟨y, p, hy, hp, hps, hbad, rfl, rfl⟩ := h
  obtain ⟨w, A, hw, hws, ha, has, _, hpos, hent, hnoise⟩ :=
    split_law (n := n) (by omega) hp hps
  let z (v : Fin 81) : ℤ := y + 3 * (v.val : ℤ)
  have hz (v : Fin 81) : ¬ (3 : ℤ) ∣ z v := by unfold z; omega
  obtain ⟨j, hj, hj', hprice⟩ := choose_length hw hws hz ha has
  choose B T ht ho hgain using fun v =>
    exists_cap (hz v) (ha v) (by omega : 2 ≤ j)
  have hb (v : Fin 81) := (ht v).output_nonneg
  have hbs (v : Fin 81) := (ht v).output_sum ((sum_scaled n _ _).trans (has v))
  have hlength : 2 ^ 293 ≤ M / 81 := noise_quotient_lower hM
  have hlo : 0 < M / 81 := by omega
  have hhi : n ≤ 10 ^ 7 := by omega
  have htelescope (v : Fin 81) :=
    noise_telescope hhi (hz v) (ha v) (has v) hj hj' hlength (ht v) (ho v)
  have hdef := mix_deficit (by omega) hw hws hb hent hgain
  have haux := mix_noise hp hps hM hw hws hb (hnoise hlo) htelescope hprice
  refine ⟨j * 166, deficit (mix w B), noise (mix w B) (2 ^ (j * 166) * (M / 81)),
    by omega, by omega, ?_, ?_⟩
  · refine ⟨1, mix w B, by norm_num, ?_, ?_, ?_, rfl, rfl⟩
    · exact fun x => sum_nonneg fun v _ => mul_nonneg (hw v) (hb v x)
    · rw [sum_mix]; simpa only [hbs, mul_one] using hws
    · exact mix_support hq (by omega : j * 166 ≤ e) hw z hz (fun _ => rfl) hbad hpos ht
  · linarith only [hdef, haux]

theorem step (q : ℕ) (G : ℕ → Prop) : Step (BadReal q G) :=
  step_of_extend (laws_extend q G)

end FourRoute.Sweep

namespace FourRoute
open Route (P)

/-- For every positive target not divisible by three, the number
of odd departures and the total number of halvings are fixed in advance.
The set of requested residues can have arbitrary shape. -/
theorem route_to_set {q : ℕ} (hq : q = 99652)
    (S : Finset (ZMod (3 ^ q))) (hd : 2 * P q ≤ 2 ^ 30 * S.card)
    {u : ℕ} (hu : 0 < u) (hu3 : ¬ 3 ∣ u) :
    ∃ t : ℕ, Trace u t 5791673 3752023969 ∧ Odd t ∧ (t : ZMod (3 ^ q)) ∈ S := by
  have h := Sweep.finish (Sweep.step _ _) (warm_odd hq S hd)
  have h' := h.trace (by
    rw [mul_comm, Nat.cast_ofNat]
    exact Sweep.above_full.le) hu hu3
  subst q
  exact h'

end FourRoute
end
