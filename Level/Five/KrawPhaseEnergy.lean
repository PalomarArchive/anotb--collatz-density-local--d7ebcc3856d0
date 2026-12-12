module

public import Level.Five.KrawPhaseWord
public import Level.Five.Kraw
import Level.Dyadic.Order

/-!
# Energy on one dyadic frequency orbit

Give the two possible first bits opposite weights. At unit frequencies,
the resulting character sum is twice the sum for the remaining bits.
Full Parseval now gives the exact total energy. The conjugate orbit
occupies a disjoint set with equal energy.
-/

@[expose] public section
namespace CollatzLocal.Five.Kraw
open Finset CollatzLocal.Binary CollatzPosDens.Level.FixedTime ComplexConjugate

/-- The degree-i transform on r bits, at a frequency of depth r + 1. -/
noncomputable def U (r i : ℕ) (x : ZMod (2 ^ (r + 1))) : ℂ :=
  ((2 : ℂ) ^ r)⁻¹ * ∑ v ∈ allWords r,
    (K r (ones v) i : ℂ) * ZMod.stdAddChar (x * residue (r + 1) v)

private noncomputable def signal (h : ℕ) (f : BWord → ℝ) (x : ZMod (2 ^ h)) : ℂ :=
  ∑ v ∈ allWords h, (f v : ℂ) * ZMod.stdAddChar (x * residue h v)

private theorem pair {h : ℕ} (x y z : ZMod (2 ^ h)) (a b : ℝ) :
    (a * ZMod.stdAddChar (x * y)) * conj (b * ZMod.stdAddChar (x * z)) =
      ((a : ℂ) * b) * ZMod.stdAddChar (x * (y - z)) := by
  rw [map_mul (starRingEnd ℂ), Complex.conj_ofReal, mul_mul_mul_comm, ← AddChar.map_neg_eq_conj,
    ← AddChar.map_add_eq_mul, mul_sub, sub_eq_add_neg]

private theorem signal_energy (h : ℕ) (f : BWord → ℝ) :
    ∑ x : ZMod (2 ^ h), ‖signal h f x‖ ^ 2 = (2 : ℝ) ^ h * ∑ v ∈ allWords h, f v ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  simp_rw [← Complex.mul_conj', signal, map_sum, sum_mul_sum, pair]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun v hv => ?_
  rw [sum_comm]
  simp_rw [← mul_sum, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar _), sub_eq_zero]
  rw [sum_eq_single_of_mem v hv]
  · simp [ZMod.card]; ring
  · intro w hw hne
    have hn : residue h v ≠ residue h w := fun h' => hne (residue_inj h hv hw h').symm
    simp [hn]

private theorem signal_neg (h : ℕ) (f : BWord → ℝ) (x : ZMod (2 ^ h)) :
    signal h f (-x) = conj (signal h f x) := by
  simp only [signal, neg_mul, AddChar.map_neg_eq_conj, map_sum, map_mul, Complex.conj_ofReal]

private noncomputable def signed (r i : ℕ) : BWord → ℝ
  | [] => 0
  | false :: v => K r (ones v) i
  | true :: v => -K r (ones v) i

private theorem signed_energy (r i : ℕ) :
    ∑ v ∈ allWords (r + 1), signed r i v ^ 2 = (2 : ℝ) ^ (r + 1) * (r.choose i : ℝ) := by
  rw [sum_words_cons]
  simp only [signed, neg_sq]
  rw [sum_words_count r (fun d => K r d i ^ 2), sum_K_sq, pow_succ]
  ring

private theorem signal_unit {r : ℕ} (i : ℕ) {x : ZMod (2 ^ (r + 1))} (hx : IsUnit x) :
    signal (r + 1) (signed r i) x = (2 : ℂ) ^ (r + 1) * U r i x := by
  rw [signal, sum_words_cons, U, pow_succ' (2 : ℂ) r, ← mul_assoc, mul_assoc (2 : ℂ),
    mul_inv_cancel₀ (pow_ne_zero r (by norm_num : (2 : ℂ) ≠ 0)), mul_one,
    ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun v hv => ?_
  rw [signed, signed, residue_false, phase_true hx hv, Complex.ofReal_neg, neg_mul_neg, two_mul]

private theorem orbit_half {M h : ℕ} (hh : 3 ≤ h) (hp : M < 2 ^ (h - 2))
    {a : ZMod (2 ^ h)} (ha : IsUnit a)
    (F : ZMod (2 ^ h) → ℝ) (hF : ∀ x, 0 ≤ F x) (hs : ∀ x, F (-x) = F x) :
    ∑ l ∈ range (M + 1), F (a * 3 ^ l) ≤ (∑ x, F x) / 2 := by
  let S := (range (M + 1)).image (fun l => a * 3 ^ l)
  have hi : Set.InjOn (fun l : ℕ => a * 3 ^ l) (range (M + 1)) := by
    intro l hl j hj he
    have ho := order_three hh
    have hf : IsOfFinOrder (3 : ZMod (2 ^ h)) := orderOf_ne_zero_iff.mp (by rw [ho]; positivity)
    have hm := hf.pow_inj_mod.mp (ha.mul_left_cancel he)
    rwa [ho, Nat.mod_eq_of_lt ((mem_range_succ_iff.mp hl).trans_lt hp),
      Nat.mod_eq_of_lt ((mem_range_succ_iff.mp hj).trans_lt hp)] at hm
  have hd : Disjoint S (S.image (fun x => -x)) := by
    refine disjoint_left.mpr fun x hx hx' => ?_
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx'
    obtain ⟨l, _, rfl⟩ := mem_image.mp hy
    obtain ⟨j, _, he⟩ := mem_image.mp hx
    exact no_neg_order hh a ha l j he.symm
  have h := sum_le_sum_of_subset_of_nonneg (f := F) (subset_univ (S ∪ S.image (fun x => -x)))
    (fun x _ _ => hF x)
  rw [sum_union hd, sum_image (fun _ _ _ _ he => neg_injective he)] at h
  simp_rw [hs] at h
  rw [← sum_image hi, le_div_iff₀ (by norm_num : (0 : ℝ) < 2), mul_two]
  exact h

/-- The squared amplitudes on an initial orbit segment cost at most half a row. -/
theorem sum_U_sq {M r : ℕ} (hr : 2 ≤ r) (hp : M < 2 ^ (r - 1))
    {a : ZMod (2 ^ (r + 1))} (ha : IsUnit a) (i : ℕ) :
    ∑ l ∈ range (M + 1), ‖U r i (a * 3 ^ l)‖ ^ 2 ≤ (r.choose i : ℝ) / 2 := by
  have hp' : M < 2 ^ (r + 1 - 2) := by rwa [show r + 1 - 2 = r - 1 by omega]
  have h := orbit_half (by omega : 3 ≤ r + 1) hp' ha
    (fun x => ‖signal (r + 1) (signed r i) x‖ ^ 2)
    (fun _ => sq_nonneg _) (fun x => by rw [signal_neg, Complex.norm_conj])
  rw [signal_energy, signed_energy] at h
  apply le_of_mul_le_mul_left _ (by positivity : 0 < ((2 : ℝ) ^ (r + 1)) ^ 2)
  refine le_trans ?_ (h.trans_eq (by ring))
  rw [mul_sum]
  refine sum_le_sum fun l _ => le_of_eq ?_
  rw [signal_unit i (ha.mul ((three_unit _).pow l)), norm_mul, norm_pow,
    Complex.norm_ofNat, mul_pow]

end CollatzLocal.Five.Kraw
end
