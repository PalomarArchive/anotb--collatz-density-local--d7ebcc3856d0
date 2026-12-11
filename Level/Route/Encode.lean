module

public import Level.Route.Defs

/-!
# Encoding a residue in sixty disjoint binary windows

A column of the two exponent arrays supplies one signed binary digit sum.
The column with the largest index occupies the lowest window.  Keeping the
carry as an integer allows the same induction to handle negative residues.
-/

@[expose] public section

open Finset

namespace Route

private def columnValue (n : ℕ) (f g : ℕ → ℕ) : ℤ :=
  ∑ i ∈ range (rows n), ((2 : ℤ) ^ f i - 2 ^ g i)

private def windowValue (n k : ℕ) (a b : ℕ → ℕ → ℕ) : ℤ :=
  ∑ j ∈ range k, (3 : ℤ) ^ (j+1) *
    columnValue n (fun i => a i (j+1)) (fun i => b i (j+1))

private theorem column_shift (n : ℕ) (f g : ℕ → ℕ) (r : ℕ) :
    columnValue n (fun i => f i + r) (fun i => g i + r) =
      columnValue n f g * 2 ^ r := by
  unfold columnValue
  rw [sum_mul]
  exact sum_congr rfl fun i _ => by rw [pow_add, pow_add, sub_mul]

/-- Remove one odd coefficient by Bezout and expose the remaining carry. -/
private theorem split_column {n : ℕ} (hd : ∀ x : ℤ, Digit (w n) x) (k : ℕ) (x : ℤ) :
    ∃ (f g : ℕ → ℕ) (y : ℤ),
      (∀ i < rows n, f i < width n ∧ g i < width n) ∧
      x = 3 ^ (k+1) * columnValue n f g + 2 ^ width n * y := by
  obtain ⟨c, d, hc⟩ : IsCoprime ((3 : ℤ) ^ (k+1)) (2 ^ width n) := by
    apply IsCoprime.pow
    exact ⟨1, -1, by norm_num⟩
  obtain ⟨f, g, hfg, he⟩ := hd (c * x)
  change columnValue n f g ≡ c * x [ZMOD (2 : ℤ) ^ width n] at he
  obtain ⟨z, hz⟩ := Int.modEq_iff_add_fac.mp he
  refine ⟨f, g, 3 ^ (k+1) * z + d * x, hfg, ?_⟩
  calc
    x = (c * 3 ^ (k+1) + d * 2 ^ width n) * x := by rw [hc, one_mul]
    _ = 3 ^ (k+1) * (c * x) + 2 ^ width n * (d * x) := by ring
    _ = _ := by rw [hz]; ring

private def insertColumn (n k : ℕ) (a : ℕ → ℕ → ℕ) (f : ℕ → ℕ) (i j : ℕ) : ℕ :=
  if j = k+1 then f i + 1 else a i j + width n

private theorem insert_value (n k : ℕ) (a b : ℕ → ℕ → ℕ) (f g : ℕ → ℕ) :
    windowValue n (k+1) (insertColumn n k a f) (insertColumn n k b g) =
      windowValue n k a b * 2 ^ width n + 3 ^ (k+1) * columnValue n f g * 2 := by
  unfold windowValue
  rw [sum_range_succ, sum_mul]
  apply congrArg₂ (· + ·)
  · refine sum_congr rfl ?_
    intro j hj
    have hne : j+1 ≠ k+1 := by
      have := mem_range.mp hj
      omega
    simp only [insertColumn, ite_eq_right hne]
    rw [column_shift n (fun i => a i (j+1)) (fun i => b i (j+1)), mul_assoc]
  · simp only [insertColumn, ite_true]
    rw [column_shift n f g 1, pow_one, mul_assoc]

private theorem encode_windows {n : ℕ} (hd : ∀ x : ℤ, Digit (w n) x) (k : ℕ) (x : ℤ) :
    ∃ (a b : ℕ → ℕ → ℕ) (u : ℤ),
      (∀ i < rows n, ∀ j < k,
        (k-1-j)*width n+1 ≤ a i (j+1) ∧ a i (j+1) ≤ (k-j)*width n ∧
        (k-1-j)*width n+1 ≤ b i (j+1) ∧ b i (j+1) ≤ (k-j)*width n) ∧
      2*x = windowValue n k a b + 2 ^ (k*width n+1) * u := by
  induction k generalizing x with
  | zero =>
    refine ⟨fun _ _ => 0, fun _ _ => 0, x, ?_, ?_⟩
    · intro i hi j hj
      omega
    · simp [windowValue]
  | succ k ih =>
    obtain ⟨f, g, y, hfg, hx⟩ := split_column hd k x
    obtain ⟨a, b, u, hab, hy⟩ := ih y
    refine ⟨insertColumn n k a f, insertColumn n k b g, u, ?_, ?_⟩
    · intro i hi j hj
      by_cases he : j = k
      · subst j
        obtain ⟨hf, hg⟩ := hfg i hi
        simp only [insertColumn, ite_true, Nat.add_sub_cancel, Nat.sub_self, zero_mul,
          Nat.add_sub_cancel_left, one_mul]
        omega
      · have hjk : j < k := by omega
        have hne : j+1 ≠ k+1 := by omega
        have lo : (k+1-1-j)*width n = (k-1-j)*width n + width n := by
          rw [show k+1-1-j = k-1-j+1 by omega, Nat.add_mul, one_mul]
        have up : (k+1-j)*width n = (k-j)*width n + width n := by
          rw [show k+1-j = k-j+1 by omega, Nat.add_mul, one_mul]
        have h := hab i hi j hjk
        simp only [insertColumn, ite_eq_right hne, lo, up]
        omega
    · have carry : (2 : ℤ) ^ ((k+1)*width n+1) =
          2 ^ (k*width n+1) * 2 ^ width n := by
        rw [← pow_add, Nat.add_mul, one_mul, Nat.add_right_comm]
      rw [insert_value, hx, carry]
      linear_combination (2 : ℤ) ^ width n * hy

private theorem sum_tails (n : ℕ) (a b : ℕ → ℕ → ℕ) :
    (∑ i ∈ range (rows n), (tail (a i) - tail (b i))) = windowValue n 60 a b := by
  simp only [tail, add_sub_add_right_eq_sub, ← sum_sub_distrib, ← mul_sub]
  rw [sum_comm]
  unfold windowValue columnValue
  simp_rw [mul_sum]

/-- The missing bit at position zero forces the encoded residue to be even.
The encoding itself works for every size admitting the digit hypothesis. -/
theorem encode {n : ℕ} (hs : Size n) (hd : ∀ x : ℤ, Digit (w n) x) (x : ℤ) :
    ∃ a b : ℕ → ℕ → ℕ,
      (∀ i < rows n, ∀ j < 60,
        (59-j)*width n+1 ≤ a i (j+1) ∧ a i (j+1) ≤ (60-j)*width n ∧
        (59-j)*width n+1 ≤ b i (j+1) ∧ b i (j+1) ≤ (60-j)*width n) ∧
      (∑ i ∈ range (rows n), (tail (a i) - tail (b i))) ≡
        2*x [ZMOD (2 : ℤ) ^ (bits n+1)] := by
  let _ := hs
  obtain ⟨a, b, u, hab, h⟩ := encode_windows hd 60 x
  refine ⟨a, b, hab, ?_⟩
  rw [sum_tails]
  exact Int.modEq_iff_add_fac.mpr ⟨u, h⟩

end Route
