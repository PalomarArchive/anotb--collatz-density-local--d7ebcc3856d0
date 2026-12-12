module

public import Level.Five.PrefixMarkMax
public import Level.Five.PrefixMarkGroup

/-!
# Exact totals as finite binary packets

For total `k + 1`, the first `k` bits must contain exactly one fewer
one than the required number of letters. The last bit is forced, so
the modulus of the slice is the packet norm divided by `2 ^ (k + 1)`.
-/

@[expose] public section
namespace CollatzLocal.Five.Marked
open Finset CollatzPosDens CollatzPosDens.Level.FixedTime CollatzLocal.Binary

theorem stop_le_length (d : ℕ) (w : BWord) : stop d w ≤ w.length := by
  induction w generalizing d with
  | nil => cases d <;> simp [stop]
  | cons b w ih =>
    cases d with
    | zero => simp [stop]
    | succ d =>
      cases b
      · rw [stop, List.length_cons, Nat.add_comm]
        exact Nat.succ_le_succ (ih _)
      · rw [stop, List.length_cons, Nat.add_comm]
        exact Nat.succ_le_succ (ih _)

theorem core_vanish (s d : ℕ) (x : ResidueGroup s) {f : ℕ → ℂ}
    (hf : ∀ n, d ≤ n → f n = 0) : core s d x f = 0 := by
  unfold core
  have he (w : {w : Word | w.length = d}) : term s x f w = 0 := by
    have hw : (w : Word).length = d := w.property
    rw [term, hf _ (hw.ge.trans (Word.length_le_valSum _)), mul_zero]
  simp [he]

theorem fiber_vanish {s d t j : ℕ} (x : ResidueGroup s) (hd : d ≤ j) {f : ℕ → ℂ}
    (hf : ∀ n, n ≤ t → f n = 0) : fiber s d t j x f = 0 := by
  rw [fiber]
  refine sum_eq_zero fun w hw => ?_
  obtain ⟨hw, he⟩ := mem_filter.mp hw
  rw [← norm_eq_zero, branch_exhausted x f (hd.trans_eq he.symm),
    hf _ ((stop_le_length d w).trans_eq (mem_allWords.mp hw)), norm_zero]

private def atom (k n : ℕ) : ℂ := if n = k then 1 else 0

private theorem atom_bounded (k : ℕ) : Bounded (atom k) := by
  intro n
  by_cases h : n = k <;> simp [atom, h]

private theorem atom_one (s : ℕ) (x : ResidueGroup s) : ‖core s 1 x (atom 1)‖ = 1 / 2 := by
  have he : core s 1 (x * 2⁻¹) (shift 1 (atom 1)) = 0 := by
    refine core_vanish _ _ _ fun n hn => ?_
    rw [shift, atom, ite_eq_right (by omega)]
  have h := congrArg norm (cut_step s 0 x (atom_bounded 1))
  rw [he, zero_add, core_zero, shift, show atom 1 (1 + 0) = 1 by rfl,
    mul_one, norm_mul, Complex.norm_ofNat, zero_add, AddChar.norm_apply] at h
  linarith only [h]

theorem slice_zero (s : ℕ) (x : ResidueGroup (s + 1)) : slice (s + 1) x 0 = 0 := by
  change core (s + 1) (s + 1) x (atom 0) = 0
  exact core_vanish _ _ _ fun n hn => ite_eq_right (by omega : ¬ n = 0)

theorem norm_slice_succ (s k : ℕ) (x : ResidueGroup (s + 1)) :
    ‖slice (s + 1) x (k + 1)‖ = ‖packet (s + 1) k s x‖ / 2 ^ (k + 1) := by
  have hs : shift k (atom (k + 1)) = atom 1 := by
    funext n
    simp [atom, shift]
  have h : (2 : ℂ) ^ k * slice (s + 1) x (k + 1) =
      fiber (s + 1) (s + 1) k s x (atom (k + 1)) := by
    refine (core_grouped (s + 1) (s + 1) k x (atom_bounded (k + 1))).trans ?_
    refine sum_eq_single s ?_ ?_
    · intro j _ hj
      rcases lt_or_gt_of_ne hj with hlt | hgt
      · rw [fiber_lt (by omega : j < s + 1), hs]
        have hz : ∀ n, s + 1 - j ≤ n → atom 1 n = 0 := by
          intro n hn
          rw [atom, ite_eq_right (by omega)]
        rw [core_vanish _ _ _ hz, mul_zero]
      · apply fiber_vanish x hgt
        intro n hn
        rw [atom, ite_eq_right (by omega)]
    · intro hnot
      have hlt : k < s := Nat.lt_of_not_ge (mt mem_range_succ_iff.mpr hnot)
      have hz := norm_packet_le _ k s x
      rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, norm_le_zero_iff] at hz
      rw [fiber_lt (Nat.lt_succ_self s), hz, zero_mul]
  rw [fiber_lt (Nat.lt_succ_self s), show s.succ - s = 1 by omega, hs] at h
  have he := congrArg norm h
  rw [norm_mul, norm_pow, Complex.norm_ofNat, norm_mul, atom_one] at he
  rw [eq_div_iff (by positivity), pow_succ]
  linarith only [he]

end CollatzLocal.Five.Marked
end
