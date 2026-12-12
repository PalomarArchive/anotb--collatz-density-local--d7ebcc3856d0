module

public import Level.Five.SmoothSplit
public import Level.Five.SmoothLift
public import Level.Five.CapacityJoint
public import Level.Five.IntervalAdd

/-!
# A cyclic interval from an expanding digit relation

Each digit move can be implemented by adding one element of T, up to
a common baseline and a carry c times B. Offsetting the ideal label by
K times B makes the difference from the actual output a nonnegative
shift of at most 2K. The entropy estimate charges precisely the lost
fraction of the common interval and the ratio of noise lengths.
-/

@[expose] public section
namespace FourRoute.Smooth
open Finset Real

variable {α : Type*} [Fintype α] [AddCommGroup α] {N K L M : ℕ}

/-- One baseline, chosen before the move, works for every allowed pair. -/
def Realized (R : Fin N → Fin N → Prop) (T : Finset α) (a B : α) (K : ℕ) : Prop :=
  ∃ t₀ ∈ T, ∀ i j, R i j → ∃ t ∈ T, ∃ c : ℤ,
    i.val • a + t - t₀ = j.val • a + c • B ∧ |c| < (K : ℤ)

private theorem carry_index {c : ℤ} (hc : |c| < (K : ℤ)) :
    ∃ k : ℕ, k ≤ 2 * K ∧ c + k = (K : ℤ) := by
  obtain ⟨hlo, hhi⟩ := abs_lt.mp hc
  exact ⟨((K : ℤ) - c).toNat, by omega, by omega⟩

omit [Fintype α] in
private theorem align {a B t t₀ b : α} {i j : ℕ} {c : ℤ}
    (he : i • a + t - t₀ = j • a + c • B) (hc : |c| < (K : ℤ)) (hl : 2 * K < L) :
    ∃ k : ℕ, k + (L - 2 * K) ≤ L ∧
      i • a + b + t + k • B = (t₀ + j • a + K • B) + b := by
  obtain ⟨k, hk, hck⟩ := carry_index hc
  have hB : c • B + k • B = K • B := by
    rw [← natCast_zsmul, ← add_zsmul, hck, natCast_zsmul]
  refine ⟨k, by omega, ?_⟩
  calc
    _ = (i • a + t - t₀) + k • B + t₀ + b := by abel
    _ = _ := by rw [he, add_assoc (j • a), hB]; abel

/-- Compare the gain from a digit cell with a move, allowing a second
interval of noise on both endpoints. -/
theorem refined_gain (hN : 0 < N) {R : Fin N → Fin N → Prop}
    (hR : ∀ x, ∃ y, R x y) (he : Expands R) {T : Finset α} {a B : α}
    (hr : Realized R T a B K) (hl : 2 * K < L)
    {W : α → ℝ} (hw : ∀ x, 0 ≤ W x) (hs : ∑ x, W x = 1) :
    (12 / 125 : ℝ) * (ent (convolve W (interval a N)) - ent W) ≤
      capacity T W + (ent (convolve W (interval B L)) - ent W) +
        (2 * (K : ℝ) / L) * log (Fintype.card α) := by
  have : NeZero N := ⟨hN.ne'⟩
  obtain ⟨t₀, ht₀, hrow⟩ := hr
  let s := fun i : Fin N => i.val • a
  let s' := fun i : Fin N => t₀ + i.val • a + K • B
  let J := refinement s W
  have hJ : ∑ z, J z = 1 := sum_refinement hN s hs
  obtain ⟨q, A, ht, hq, hqs, _, hg⟩ :=
    entropy_transport_joint R hR he J (refinement_nonneg hw s) hJ
  have hmove (x y : Fin N × α) (hxy : x.2 = y.2 ∧ R x.1 y.1) :
      ∃ t ∈ T, ∃ k : ℕ, k + (L - 2 * K) ≤ L ∧
        assemble s x + t + k • B = assemble s' y := by
    obtain ⟨t, hmem, c, hc, hsmall⟩ := hrow x.1 y.1 hxy.2
    refine ⟨t, hmem, ?_⟩
    unfold assemble
    rw [hxy.1]
    exact align hc hsmall hl
  have hu := transport_bound ht hJ ⟨t₀, ht₀⟩ (assemble s) (assemble s') B
    (Nat.sub_pos_of_lt hl) (Nat.sub_le L (2 * K)) hmove
  have hpush : push J (assemble s) = W := push_refinement hN s W
  have hres : ent (fun b => ∑ i, J (i, b)) = ent (convolve W (interval a N)) :=
    ent_residual a N W
  have hent : ent J = ent W + log N := ent_refinement hN s hs
  have hl' : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hfrac : 1 - ((L - 2 * K : ℕ) : ℝ) / L = (2 * (K : ℝ) / L) := by
    rw [Nat.cast_sub hl.le, Nat.cast_mul, Nat.cast_ofNat]
    field_simp
    ring
  rw [hpush, hfrac] at hu
  rw [Fintype.card_fin, hres, hent] at hg
  linarith only [hg, hu, ent_assemble hN s' hq hqs]

/-- The auxiliary noise costs at most L/M. The capacity used here is
that of the original input before either convolution. -/
theorem cyclic_gain (hN : 0 < N) {R : Fin N → Fin N → Prop}
    (hR : ∀ x, ∃ y, R x y) (he : Expands R) {T : Finset α} {a B : α}
    (hr : Realized R T a B K) (hl : 2 * K < L) (hM : 0 < M)
    {p : α → ℝ} (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1) :
    (12 / 125 : ℝ) * (ent (convolve (convolve p (interval B M)) (interval a N)) -
      ent (convolve p (interval B M))) ≤
      capacity T p + (L : ℝ) / M + (2 * (K : ℝ) / L) * log (Fintype.card α) := by
  have hw := interval_nonneg B M
  have hsw := sum_interval B hM
  have hT : T.Nonempty := by obtain ⟨t, ht, _⟩ := hr; exact ⟨t, ht⟩
  have h₁ := refined_gain hN hR he hr hl (convolve_nonneg hp hw)
    (by rw [sum_convolve, hsw, hs, one_mul])
  have h₂ := capacity_convolve_le hT hp hw hsw
  have h₃ := ent_convolve_interval_add_le_ratio hp hs B hM (show 0 < L by omega)
  linarith only [h₁, h₂, h₃]

end FourRoute.Smooth
end
