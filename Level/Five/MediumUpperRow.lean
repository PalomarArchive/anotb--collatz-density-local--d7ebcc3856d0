module

public import Level.Five.MediumPriceDefs
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Geometric bounds for the two sides of a tilted binomial row

An adjacent-weight comparison at a single index propagates outwards.
A shifted sum to the right costs at most C times its first atom. On
the left a doubling ratio bounds the prefix by twice its last atom.
-/

@[expose] public section
namespace CollatzLocal.Five.Medium

open Finset

noncomputable def atom (n : ℕ) (z : ℝ) (j : ℕ) : ℝ := Swap.p n j * z ^ j

theorem atom_nonneg (n : ℕ) {z : ℝ} (hz : 0 ≤ z) (j : ℕ) : 0 ≤ atom n z j := by
  unfold atom Swap.p
  positivity

theorem atom_sum (n : ℕ) (z : ℝ) :
    ∑ j ∈ range (n + 1), atom n z j = ((1 + z) / 2) ^ n := by
  rw [div_pow, add_comm (1 : ℝ) z, add_pow, sum_div]
  refine sum_congr rfl fun j _ => ?_
  rw [atom, Swap.p, one_pow]
  ring

private theorem atom_step (n : ℕ) (z : ℝ) (j : ℕ) :
    atom n z (j + 1) * ((j : ℝ) + 1) = atom n z j * ((n - j : ℕ) : ℝ) * z := by
  have hc : (n.choose (j + 1) : ℝ) * ((j : ℝ) + 1) =
      (n.choose j : ℝ) * ((n - j : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq n j
  unfold atom Swap.p
  rw [pow_succ]
  linear_combination (z ^ j * z / 2 ^ n) * hc

private theorem geom_tail {m : ℕ} {C : ℝ} (hC : 0 ≤ C) (f : ℕ → ℝ)
    (hf : ∀ j, 0 ≤ f j) (h : ∀ j, m ≤ j → C * f (j + 1) ≤ (C - 1) * f j) (n : ℕ) :
    (∑ j ∈ range (n + 1), if m ≤ j then f j else 0) ≤ C * f m := by
  have aux (r a : ℕ) (ha : m ≤ a) : ∑ i ∈ range r, f (a + i) ≤ C * f a := by
    induction r generalizing a with
    | zero => simpa using mul_nonneg hC (hf a)
    | succ r ih =>
      rw [sum_range_succ', Nat.add_zero]
      have he (i : ℕ) : a + (i + 1) = a + 1 + i := by omega
      rw [sum_congr rfl (fun i _ => congrArg f (he i))]
      exact (add_le_add (ih (a + 1) (by omega)) le_rfl).trans (by linarith only [h a ha])
  by_cases hm : m ≤ n + 1
  · have hzero : (∑ j ∈ range m, if m ≤ j then f j else 0) = 0 :=
      sum_eq_zero fun j hj => ite_eq_right (not_le.mpr (mem_range.mp hj))
    rw [← Nat.add_sub_of_le hm, sum_range_add, hzero, zero_add]
    refine le_trans (le_of_eq ?_) (aux (n + 1 - m) m le_rfl)
    exact sum_congr rfl fun i _ => ite_eq_left (Nat.le_add_right m i)
  rw [sum_eq_zero (fun j hj => ite_eq_right (show ¬m ≤ j by have := mem_range.mp hj; omega))]
  exact mul_nonneg hC (hf _)

private theorem atom_step_right {n m : ℕ} {z C : ℝ} (hz : 0 ≤ z) (hC : 1 ≤ C)
    (hm : C * ((n - m : ℕ) : ℝ) * z ≤ (C - 1) * ((m : ℝ) + 1)) (j : ℕ) (hj : m ≤ j) :
    C * atom n z (j + 1) ≤ (C - 1) * atom n z j := by
  have he : C * ((n - j : ℕ) : ℝ) * z ≤ (C - 1) * ((j : ℝ) + 1) := by
    refine le_trans ?_ (hm.trans ?_)
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (Nat.sub_le_sub_left hj n)) (zero_le_one.trans hC)) hz
    · exact mul_le_mul_of_nonneg_left (add_le_add_left (Nat.cast_le.mpr hj) _) (sub_nonneg.mpr hC)
  apply le_of_mul_le_mul_right _ (by positivity : (0 : ℝ) < (j : ℝ) + 1)
  rw [mul_assoc, atom_step]
  have hp := mul_le_mul_of_nonneg_left he (atom_nonneg n hz j)
  linarith only [hp]

/-- Upper tail including its first count. -/
theorem atom_tail {n m : ℕ} {z C : ℝ} (hz : 0 ≤ z) (hC : 1 ≤ C)
    (hm : C * ((n - m : ℕ) : ℝ) * z ≤ (C - 1) * ((m : ℝ) + 1)) :
    (∑ j ∈ range (n + 1), if m ≤ j then atom n z j else 0) ≤ C * atom n z m :=
  geom_tail (zero_le_one.trans hC) _ (atom_nonneg n hz) (atom_step_right hz hC hm) _

/-- Upper tail strictly beyond the reference count. -/
theorem atom_tail_strict {n m : ℕ} {z C : ℝ} (hz : 0 ≤ z) (hC : 1 ≤ C)
    (hm : C * ((n - m : ℕ) : ℝ) * z ≤ (C - 1) * ((m : ℝ) + 1)) :
    (∑ j ∈ range (n + 1), if m < j then atom n z j else 0) ≤ (C - 1) * atom n z m := by
  have step := atom_step_right hz hC hm
  exact (geom_tail (m := m + 1) (zero_le_one.trans hC) _ (atom_nonneg n hz)
    (fun j hj => step j (by omega)) n).trans (step m le_rfl)

private theorem atom_step_left {n m : ℕ} {z : ℝ} (hz : 0 < z) (hm : m ≤ n)
    (hr : 2 * (m : ℝ) ≤ ((n - m + 1 : ℕ) : ℝ) * z) (j : ℕ) (hj : j < m) :
    2 * atom n z j ≤ atom n z (j + 1) := by
  have hn : 0 < n - j := by omega
  have he : 2 * ((j : ℝ) + 1) ≤ ((n - j : ℕ) : ℝ) * z := by
    refine le_trans ?_ (hr.trans ?_)
    · exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.succ_le_of_lt hj) (by norm_num)
    · exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) hz.le
  apply le_of_mul_le_mul_right _ (by positivity : (0 : ℝ) < ((n - j : ℕ) : ℝ) * z)
  calc
    _ = atom n z (j + 1) * (2 * ((j : ℝ) + 1)) := by
      rw [mul_left_comm (atom n z (j + 1)) 2, atom_step]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left he (atom_nonneg n hz.le _)

/-- Lower tail including its last count. -/
theorem atom_head {n m : ℕ} {z : ℝ} (hz : 0 < z) (hm : m ≤ n)
    (hr : 2 * (m : ℝ) ≤ ((n - m + 1 : ℕ) : ℝ) * z) :
    (∑ j ∈ range (n + 1), if j ≤ m then atom n z j else 0) ≤ 2 * atom n z m := by
  have he : (range (n + 1)).filter (fun j => j ≤ m) = range (m + 1) := by
    ext j
    simp only [mem_filter, mem_range_succ_iff]
    omega
  rw [← sum_filter, he]
  have aux (r : ℕ) (hr' : r ≤ m) : ∑ j ∈ range (r + 1), atom n z j ≤ 2 * atom n z r := by
    induction r with
    | zero =>
      rw [sum_range_one]
      linarith only [atom_nonneg n hz.le 0]
    | succ r ih =>
      rw [sum_range_succ]
      have h := (ih (by omega)).trans (atom_step_left hz hm hr r hr')
      linarith only [h]
  exact aux m le_rfl

end CollatzLocal.Five.Medium
end
