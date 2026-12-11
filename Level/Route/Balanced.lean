module

public import Level.Route.Defs

/-!
# Balanced signed powers from a cyclic window

In a word of length 4u with z zeros, a cyclic interval of length z contains
at most u ones on average. Its complement has exactly as many zeros as the
interval has ones. Encode the interval directly and complement the outside
digits, paying at most two interval endpoint corrections of each sign.
-/

@[expose] public section

open Finset

namespace Route

namespace Balanced

private def seg {R : Type*} [AddCommMonoid R] (d : ℕ → R) (a n : ℕ) : R :=
  ∑ j ∈ range n, d (a + j)

private theorem seg_split {R : Type*} [AddCommMonoid R] (d : ℕ → R)
    {a b c N : ℕ} (h : a + b + c = N) :
    seg d 0 N = seg d 0 a + seg d a b + seg d (a + b) c := by
  rw [← h]
  simp only [seg, zero_add]
  rw [sum_range_add d (a + b) c, sum_range_add d a b]

private theorem seg_le (d : ℕ → ℕ) (hd : ∀ i, d i ≤ 1) (a n : ℕ) : seg d a n ≤ n := by
  calc
    _ ≤ ∑ _j ∈ range n, 1 := sum_le_sum fun j _ => hd (a + j)
    _ = n := by simp

private def cyclic (d : ℕ → ℕ) (N a n : ℕ) := ∑ i ∈ range n, d ((a + i) % N)

private theorem straight (d : ℕ → ℕ) {N a n : ℕ} (h : a + n ≤ N) :
    cyclic d N a n = seg d a n := by
  apply sum_congr rfl
  intro i hi
  rw [Nat.mod_eq_of_lt (show a + i < N by have := mem_range.mp hi; omega)]

private theorem across (d : ℕ → ℕ) {N a b c : ℕ} (h : a + b = N) (hc : c ≤ N) :
    cyclic d N a (b + c) = seg d a b + seg d 0 c := by
  unfold cyclic
  rw [sum_range_add]
  congr 1
  · exact straight d h.le
  · apply sum_congr rfl
    intro i hi
    rw [← add_assoc, h, add_comm N i, Nat.add_mod_right, zero_add,
      Nat.mod_eq_of_lt ((mem_range.mp hi).trans_le hc)]

private theorem full (d : ℕ → ℕ) {N j : ℕ} (hj : j ≤ N) :
    (∑ i ∈ range N, d ((i + j) % N)) = seg d 0 N := by
  have h := across d (a := j) (b := N - j) (Nat.add_sub_of_le hj) hj
  rw [Nat.sub_add_cancel hj] at h
  have h' := sum_range_add d j (N - j)
  rw [Nat.add_sub_of_le hj] at h'
  simp only [cyclic, seg, zero_add] at h ⊢
  rw [h', add_comm (∑ i ∈ range j, d i), ← h]
  apply sum_congr rfl
  intro i _
  rw [add_comm i j]

private theorem window (u : ℕ) (hu : 0 < u) (d : ℕ → ℕ) {z : ℕ}
    (hz : z + seg d 0 (4 * u) = 4 * u) :
    ∃ a < 4 * u, cyclic d (4 * u) a z ≤ u := by
  have hsum : (∑ a ∈ range (4 * u), cyclic d (4 * u) a z) = z * seg d 0 (4 * u) := by
    unfold cyclic
    rw [sum_comm]
    calc
      _ = ∑ _j ∈ range z, seg d 0 (4 * u) :=
        sum_congr rfl fun j hj => full d (show j ≤ 4 * u by have := mem_range.mp hj; omega)
      _ = _ := by simp
  have avg : z * seg d 0 (4 * u) ≤ 4 * u * u := by
    have h : (z : ℤ) + seg d 0 (4 * u) = 4 * u := by exact_mod_cast hz
    have aux : (z : ℤ) * seg d 0 (4 * u) ≤ 4 * u * u := by
      nlinarith [sq_nonneg ((z : ℤ) - 2 * u)]
    exact_mod_cast aux
  by_contra! bad
  have hlt : (∑ _a ∈ range (4 * u), u) < ∑ a ∈ range (4 * u), cyclic d (4 * u) a z :=
    sum_lt_sum_of_nonempty ⟨0, mem_range.mpr (by omega)⟩
      fun a ha => bad a (mem_range.mp ha)
  rw [hsum] at hlt
  simp only [sum_const, card_range, smul_eq_mul] at hlt
  exact (not_lt_of_ge avg) hlt

private def weighted (d : ℕ → ℕ) (i : ℕ) : ℤ := (d i : ℤ) * 2 ^ i

private theorem expand (N : ℕ) (x : ℤ) :
    ∃ (d : ℕ → ℕ) (t : ℤ), (∀ i, d i ≤ 1) ∧
      x = (∑ i ∈ range N, weighted d i) + 2 ^ N * t := by
  induction N generalizing x with
  | zero => exact ⟨fun _ => 0, x, by simp⟩
  | succ n ih =>
    obtain ⟨d, t, hd, hv⟩ := ih (x / 2)
    let e : ℕ → ℕ
      | 0 => (x % 2).toNat
      | i + 1 => d i
    refine ⟨e, t, ?_, ?_⟩
    · rintro (_ | i)
      · change (x % 2).toNat ≤ 1
        omega
      · exact hd i
    · have he : x = 2 * (x / 2) + weighted e 0 := by
        change x = 2 * (x / 2) + ((x % 2).toNat : ℤ) * 2 ^ 0
        omega
      have hs : (∑ i ∈ range n, weighted e (i + 1)) = 2 * ∑ i ∈ range n, weighted d i := by
        rw [mul_sum]
        apply sum_congr rfl
        intro i _
        change (d i : ℤ) * 2 ^ (i + 1) = 2 * ((d i : ℤ) * 2 ^ i)
        rw [pow_succ]
        ring
      rw [sum_range_succ', hs, pow_succ]
      linear_combination he + 2 * hv

private def val (l : List ℕ) : ℤ := (l.map (fun i => (2 : ℤ) ^ i)).sum

private theorem val_cons (i : ℕ) (l : List ℕ) :
    val (i :: l) = 2 ^ i + val l := by simp [val]

private theorem val_append (l r : List ℕ) :
    val (l ++ r) = val l + val r := by simp [val]

private theorem val_nil : val [] = 0 := by simp [val]

/-- Lists of the one positions and zero positions of a contiguous block. -/
private theorem splitDigits (d : ℕ → ℕ) (hd : ∀ i, d i ≤ 1) (a n : ℕ) :
    ∃ p q : List ℕ, p.length = seg d a n ∧ p.length + q.length = n ∧
      (∀ i ∈ p, i < a + n) ∧ (∀ i ∈ q, i < a + n) ∧
      val p = seg (weighted d) a n ∧ val p + val q + 2 ^ a = 2 ^ (a + n) := by
  induction n with
  | zero => exact ⟨[], [], by simp [val, seg]⟩
  | succ n ih =>
    obtain ⟨p, q, hp, hl, ep, eq, hv, hall⟩ := ih
    have hnext {R : Type} [AddCommMonoid R] (f : ℕ → R) :
        seg f a (n + 1) = seg f a n + f (a + n) := sum_range_succ _ _
    have he : a + (n + 1) = a + n + 1 := by omega
    rw [hnext d, hnext (weighted d), he, pow_succ]
    have hcase : d (a + n) = 0 ∨ d (a + n) = 1 := by have := hd (a + n); omega
    rcases hcase with h | h
    · refine ⟨p, (a + n) :: q, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [h, add_zero, hp]
      · rw [List.length_cons]
        omega
      · exact fun i hi => (ep i hi).trans (Nat.lt_succ_self _)
      · intro i hi
        rcases List.mem_cons.mp hi with rfl | hi
        · omega
        · exact (eq i hi).trans (Nat.lt_succ_self _)
      · simp [weighted, h, hv]
      · rw [val_cons]
        omega
    · refine ⟨(a + n) :: p, q, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [h, List.length_cons, hp]
      · rw [List.length_cons]
        omega
      · intro i hi
        rcases List.mem_cons.mp hi with rfl | hi
        · omega
        · exact (ep i hi).trans (Nat.lt_succ_self _)
      · exact fun i hi => (eq i hi).trans (Nat.lt_succ_self _)
      · rw [val_cons, hv]
        simp [weighted, h, add_comm]
      · rw [val_cons]
        omega

private def Rep (N : ℕ) (x : ℤ) (a b : ℕ) : Prop :=
  ∃ p q : List ℕ, p.length ≤ a ∧ q.length ≤ b ∧
    (∀ i ∈ p, i < N) ∧ (∀ i ∈ q, i < N) ∧
    val p - val q ≡ x [ZMOD (2 : ℤ) ^ N]

private theorem Rep.add {N a b c d : ℕ} {x y : ℤ}
    (hx : Rep N x a b) (hy : Rep N y c d) :
    Rep N (x + y) (a + c) (b + d) := by
  obtain ⟨p, q, hp, hq, ep, eq, vp⟩ := hx
  obtain ⟨r, s, hr, hs, er, es, vr⟩ := hy
  refine ⟨p ++ r, q ++ s, ?_, ?_, ?_, ?_, ?_⟩
  · rw [List.length_append]
    exact Nat.add_le_add hp hr
  · rw [List.length_append]
    exact Nat.add_le_add hq hs
  · intro i hi
    exact (List.mem_append.mp hi).elim (ep i) (er i)
  · intro i hi
    exact (List.mem_append.mp hi).elim (eq i) (es i)
  · rw [val_append, val_append, add_sub_add_comm]
    exact vp.add vr

private theorem Rep.enlarge {N a b c d : ℕ} {x : ℤ}
    (hx : Rep N x a b) (ha : a ≤ c) (hb : b ≤ d) : Rep N x c d := by
  obtain ⟨p, q, hp, hq, h⟩ := hx
  exact ⟨p, q, hp.trans ha, hq.trans hb, h⟩

private theorem choices (d : ℕ → ℕ) (hd : ∀ i, d i ≤ 1)
    {N a n : ℕ} (hfit : a + n ≤ N) :
    Rep N (seg (weighted d) a n) (seg d a n) 0 ∧
    Rep N (seg (weighted d) a n) 1 (n - seg d a n + 1) := by
  obtain ⟨p, q, hp, hlen, ep, eq, hv, hall⟩ := splitDigits d hd a n
  rw [← hv, ← hp]
  have direct : Rep N (val p) p.length 0 := by
    refine ⟨p, [], le_rfl, by simp, fun i hi => (ep i hi).trans_le hfit, by simp, ?_⟩
    rw [val_nil, sub_zero]
  refine ⟨direct, ?_⟩
  by_cases hzero : n = 0
  · exact direct.enlarge (by omega) (by omega)
  have low : ∀ i ∈ a :: q, i < N := by
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · omega
    · exact (eq i hi).trans_le hfit
  have hneg : (a :: q).length ≤ n - p.length + 1 := by
    rw [List.length_cons]
    omega
  rcases lt_or_eq_of_le hfit with h | h
  · refine ⟨[a + n], a :: q, by simp, hneg, by simpa using h, low, ?_⟩
    rw [val_cons, val_nil, add_zero, val_cons]
    rw [show (2 : ℤ) ^ (a + n) - (2 ^ a + val q) = val p by omega]
  · refine ⟨[], a :: q, by simp, hneg, by simp, low, ?_⟩
    rw [val_nil, val_cons, Int.modEq_iff_add_fac]
    refine ⟨1, ?_⟩
    rw [h] at hall
    omega

private theorem assemble (u : ℕ) (hu : 0 < u) (d : ℕ → ℕ) (hd : ∀ i, d i ≤ 1) :
    Rep (4 * u) (seg (weighted d) 0 (4 * u)) (u + 2) (u + 2) := by
  let z := 4 * u - seg d 0 (4 * u)
  have hz : z + seg d 0 (4 * u) = 4 * u := Nat.sub_add_cancel (seg_le d hd 0 _)
  obtain ⟨a, ha, hw⟩ := window u hu d hz
  by_cases h : a + z ≤ 4 * u
  · let c := 4 * u - (a + z)
    have hsum : a + z + c = 4 * u := Nat.add_sub_of_le h
    rw [straight d h] at hw
    rw [seg_split d hsum] at hz
    rw [seg_split (weighted d) hsum]
    have r₁ := (choices d hd (show 0 + a ≤ 4 * u by omega)).2
    have r₂ := (choices d hd h).1
    have r₃ := (choices d hd hsum.le).2
    have e₁ := seg_le d hd 0 a
    have e₃ := seg_le d hd (a + z) c
    apply ((r₁.add r₂).add r₃).enlarge <;> omega
  · let b := 4 * u - a
    let c := z - b
    let l := a - c
    have hab : a + b = 4 * u := by omega
    have hac : c + l = a := by omega
    have hsum : c + l + b = 4 * u := by omega
    have hw' : seg d a b + seg d 0 c ≤ u := by
      rw [← across d hab (show c ≤ 4 * u by omega), show b + c = z by omega]
      exact hw
    rw [seg_split d hsum, hac] at hz
    rw [seg_split (weighted d) hsum, hac]
    have r₁ := (choices d hd (show 0 + c ≤ 4 * u by omega)).1
    have r₂ := (choices d hd (show c + l ≤ 4 * u by omega)).2
    have r₃ := (choices d hd hab.le).1
    have e₂ := seg_le d hd c l
    apply ((r₁.add r₂).add r₃).enlarge <;> omega

end Balanced

open Route.Balanced in
/-- A cyclic window balances both signed lists with at most two extra powers per side. -/
theorem signed_bits_balanced (u : ℕ) (hu : 100 ≤ u) (x : ℤ) :
    ∃ a b : List ℕ, a.length ≤ u + 2 ∧ b.length ≤ u + 2 ∧
      (∀ i ∈ a, i < 4 * u) ∧ (∀ i ∈ b, i < 4 * u) ∧
      ((a.map (fun i => (2 : ℤ) ^ i)).sum - (b.map (fun i => (2 : ℤ) ^ i)).sum)
        ≡ x [ZMOD (2 : ℤ) ^ (4 * u)] := by
  obtain ⟨d, t, hd, ht⟩ := expand (4 * u) x
  have hx : seg (weighted d) 0 (4 * u) ≡ x [ZMOD (2 : ℤ) ^ (4 * u)] := by
    rw [Int.modEq_iff_add_fac]
    exact ⟨t, by simpa only [seg, zero_add] using ht⟩
  obtain ⟨p, q, hp, hq, ep, eq, hv⟩ := assemble u (by omega) d hd
  exact ⟨p, q, hp, hq, ep, eq, hv.trans hx⟩

end Route
