module

public import Level.Route.Defs

/-!
# Balanced signed binary expansions

Each of four blocks can contribute its ones positively, or its zeros negatively
together with the difference of its two endpoint powers. Ordering the four
weights lets us bound the two list lengths simultaneously.
-/

@[expose] public section

namespace Route

private def bitValue (l : List ℕ) : ℤ := (l.map (fun i => (2 : ℤ) ^ i)).sum

private theorem bitValue_cons (i : ℕ) (l : List ℕ) :
    bitValue (i :: l) = 2 ^ i + bitValue l := by simp [bitValue]

private theorem bitValue_append (l r : List ℕ) :
    bitValue (l ++ r) = bitValue l + bitValue r := by simp [bitValue]

private theorem bitValue_nil : bitValue [] = 0 := by simp [bitValue]

/-- Split out a block of bits, retaining its quotient even for negative inputs. -/
private theorem extractBlock (n lo : ℕ) (x : ℤ) :
    ∃ (p q : List ℕ) (y : ℤ),
      p.length + q.length = n ∧ (∀ i ∈ p, i < lo + n) ∧ (∀ i ∈ q, i < lo + n) ∧
      (2 : ℤ) ^ lo * x = bitValue p + 2 ^ (lo + n) * y ∧
      bitValue p + bitValue q + 2 ^ lo = 2 ^ (lo + n) := by
  induction n generalizing lo x with
  | zero => exact ⟨[], [], x, by simp [bitValue]⟩
  | succ n ih =>
    obtain ⟨p, q, y, hlen, hp, hq, hv, hall⟩ := ih (lo + 1) (x / 2)
    have he : lo + 1 + n = lo + (n + 1) := by omega
    rw [he] at hp hq hv hall
    rw [pow_succ] at hv hall
    have hbit : x = 2 * (x / 2) ∨ x = 2 * (x / 2) + 1 := by omega
    rcases hbit with h | h
    · refine ⟨p, lo :: q, y, ?_, hp, ?_, ?_, ?_⟩
      · simp only [List.length_cons]
        omega
      · intro i hi
        rcases List.mem_cons.mp hi with rfl | hi
        · omega
        · exact hq i hi
      · linear_combination hv + (2 : ℤ) ^ lo * h
      · rw [bitValue_cons]
        linear_combination hall
    · refine ⟨lo :: p, q, y, ?_, ?_, hq, ?_, ?_⟩
      · simp only [List.length_cons]
        omega
      · intro i hi
        rcases List.mem_cons.mp hi with rfl | hi
        · omega
        · exact hp i hi
      · rw [bitValue_cons]
        linear_combination hv + (2 : ℤ) ^ lo * h
      · rw [bitValue_cons]
        linear_combination hall

private def BitsRep (u : ℕ) (x : ℤ) (a b : ℕ) : Prop :=
  ∃ p q : List ℕ, p.length ≤ a ∧ q.length ≤ b ∧
    (∀ i ∈ p, i < 4 * u) ∧ (∀ i ∈ q, i < 4 * u) ∧
    bitValue p - bitValue q ≡ x [ZMOD (2 : ℤ) ^ (4 * u)]

private theorem BitsRep.add {u a b c d : ℕ} {x y : ℤ}
    (hx : BitsRep u x a b) (hy : BitsRep u y c d) :
    BitsRep u (x + y) (a + c) (b + d) := by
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
  · rw [bitValue_append, bitValue_append, add_sub_add_comm]
    exact vp.add vr

private theorem BitsRep.enlarge {u a b c d : ℕ} {x : ℤ}
    (hx : BitsRep u x a b) (ha : a ≤ c) (hb : b ≤ d) : BitsRep u x c d := by
  obtain ⟨p, q, hp, hq, h⟩ := hx
  exact ⟨p, q, hp.trans ha, hq.trans hb, h⟩

private structure BitBlock (u : ℕ) where
  value : ℤ
  weight : ℕ
  fits : weight ≤ u
  direct : BitsRep u value weight 0
  complement : BitsRep u value 1 (u - weight + 1)

private theorem takeBlock {u : ℕ} (hu : 0 < u) (lo : ℕ) (hfit : lo + u ≤ 4 * u) (x : ℤ) :
    ∃ (B : BitBlock u) (y : ℤ), (2 : ℤ) ^ lo * x = B.value + 2 ^ (lo + u) * y := by
  obtain ⟨p, q, y, hlen, hp, hq, hv, hall⟩ := extractBlock u lo x
  have direct : BitsRep u (bitValue p) p.length 0 := by
    refine ⟨p, [], le_rfl, by simp, fun i hi => (hp i hi).trans_le hfit, by simp, ?_⟩
    rw [bitValue_nil, sub_zero]
  have low : ∀ i ∈ lo :: q, i < 4 * u := by
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · omega
    · exact (hq i hi).trans_le hfit
  have hneg : (lo :: q).length ≤ u - p.length + 1 := by
    rw [List.length_cons]
    omega
  have complement : BitsRep u (bitValue p) 1 (u - p.length + 1) := by
    rcases lt_or_eq_of_le hfit with h | h
    · refine ⟨[lo + u], lo :: q, by simp, hneg, by simpa using h, low, ?_⟩
      rw [bitValue_cons, bitValue_nil, add_zero, bitValue_cons]
      rw [show (2 : ℤ) ^ (lo + u) - (2 ^ lo + bitValue q) = bitValue p by omega]
    · refine ⟨[], lo :: q, by simp, hneg, by simp, low, ?_⟩
      rw [bitValue_nil, bitValue_cons, Int.modEq_iff_add_fac]
      refine ⟨1, ?_⟩
      rw [h] at hall
      omega
  exact ⟨⟨bitValue p, p.length, by omega, direct, complement⟩, y, hv⟩

private theorem orderBlocks {u : ℕ} (a b : BitBlock u) :
    ∃ x y : BitBlock u, x.weight = min a.weight b.weight ∧
      y.weight = max a.weight b.weight ∧ x.weight ≤ y.weight ∧
      x.value + y.value = a.value + b.value := by
  rcases le_total a.weight b.weight with h | h
  · exact ⟨a, b, (min_eq_left h).symm, (max_eq_right h).symm, h, rfl⟩
  · exact ⟨b, a, (min_eq_right h).symm, (max_eq_left h).symm, h, add_comm _ _⟩

private def bitLimit (u : ℕ) : ℕ := 6 * (u / 5 + 1) + 10

private theorem orderedBlocks {u : ℕ} (a b c d : BitBlock u)
    (hab : a.weight ≤ b.weight) (hbc : b.weight ≤ c.weight) (hcd : c.weight ≤ d.weight) :
    BitsRep u (a.value + b.value + c.value + d.value) (bitLimit u) (bitLimit u) := by
  unfold bitLimit
  have ha := a.fits
  by_cases h : 5 * (a.weight + b.weight + c.weight) ≤ 6 * u
  · apply (((a.direct.add b.direct).add c.direct).add d.complement).enlarge <;> omega
  by_cases g : 5 * (a.weight + b.weight) ≤ 6 * u
  · apply (((a.direct.add b.direct).add c.complement).add d.complement).enlarge <;> omega
  · apply (((a.direct.add b.complement).add c.complement).add d.complement).enlarge <;> omega

private theorem combineBlocks {u : ℕ} (a b c d : BitBlock u) :
    BitsRep u (a.value + b.value + c.value + d.value) (bitLimit u) (bitLimit u) := by
  obtain ⟨e, f, _, _, hef, h₁⟩ := orderBlocks a b
  obtain ⟨g, h, _, _, hgh, h₂⟩ := orderBlocks c d
  obtain ⟨i, j, hi, hj, hij, h₃⟩ := orderBlocks e g
  obtain ⟨k, l, hk, hl, hkl, h₄⟩ := orderBlocks f h
  obtain ⟨o, p, ho, hp, hop, h₅⟩ := orderBlocks j k
  have hik : i.weight ≤ k.weight := by
    rw [hi, hk]
    exact min_le_min hef hgh
  have hjl : j.weight ≤ l.weight := by
    rw [hj, hl]
    exact max_le_max hef hgh
  have hio : i.weight ≤ o.weight := by
    rw [ho]
    exact le_min hij hik
  have hpl : p.weight ≤ l.weight := by
    rw [hp]
    exact max_le hjl hkl
  rw [show a.value + b.value + c.value + d.value = i.value + o.value + p.value + l.value by omega]
  exact orderedBlocks i o p l hio hop hpl

/-- A balanced sum of signed powers with exponents strictly below the modulus width. -/
theorem signed_bits (u : ℕ) (hu : 100 ≤ u) (x : ℤ) :
    ∃ a b : List ℕ, a.length ≤ 6 * (u / 5 + 1) + 10 ∧ b.length ≤ 6 * (u / 5 + 1) + 10 ∧
      (∀ i ∈ a, i < 4 * u) ∧ (∀ i ∈ b, i < 4 * u) ∧
      ((a.map (fun i => (2 : ℤ) ^ i)).sum - (b.map (fun i => (2 : ℤ) ^ i)).sum)
        ≡ x [ZMOD (2 : ℤ) ^ (4 * u)] := by
  have h : 0 < u := by omega
  obtain ⟨a, y, ha⟩ := takeBlock h 0 (by omega) x
  obtain ⟨b, z, hb⟩ := takeBlock h u (by omega) y
  obtain ⟨c, v, hc⟩ := takeBlock h (2 * u) (by omega) z
  obtain ⟨d, t, hd⟩ := takeBlock h (3 * u) (by omega) v
  rw [pow_zero, one_mul, zero_add] at ha
  rw [show u + u = 2 * u by omega] at hb
  rw [show 2 * u + u = 3 * u by omega] at hc
  rw [show 3 * u + u = 4 * u by omega] at hd
  have hx : a.value + b.value + c.value + d.value ≡ x [ZMOD (2 : ℤ) ^ (4 * u)] := by
    rw [Int.modEq_iff_add_fac]
    exact ⟨t, by omega⟩
  obtain ⟨p, q, hp, hq, ep, eq, hv⟩ := combineBlocks a b c d
  exact ⟨p, q, hp, hq, ep, eq, hv.trans hx⟩

end Route
