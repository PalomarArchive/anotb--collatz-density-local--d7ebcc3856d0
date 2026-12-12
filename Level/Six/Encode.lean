module

public import Level.Six.Block

/-! # Realizing binary moves in rows of seven marks -/

@[expose] public section
namespace NineRoute

open Finset
open scoped Pointwise
open Route (P width bits)
open Route.Moment (Marks pt)

/-- Fill each row from slot 7 back to slot 1.  Unused slots stay above the
binary modulus, in strictly decreasing order. -/
private def slot (m j : ℕ) (f : ℕ → ℕ) (i k : ℕ) : ℕ :=
  if i * 7 + (7 - k) < j then f (i * 7 + (7 - k)) + 1 else m + (8 - k)

private theorem slot_bounds {m j : ℕ} {f : ℕ → ℕ} (hf : ∀ u < j, f u < m)
    (i k : ℕ) (hk : 1 ≤ k) (hu : k ≤ 7) :
    0 < slot m j f i k ∧ slot m j f i k ≤ m + 7 := by
  unfold slot
  split
  · rename_i h
    have := hf _ h
    omega
  · omega

private theorem slot_decr {m j : ℕ} {f : ℕ → ℕ} (hf : ∀ u < j, f u < m)
    (hs : ∀ u v : ℕ, u < v → v < j → f u < f v)
    (i k : ℕ) (hk : k < 7) :
    slot m j f i (k + 1) < slot m j f i k := by
  have hlt : i * 7 + (7 - (k + 1)) < i * 7 + (7 - k) := by omega
  unfold slot
  by_cases h : i * 7 + (7 - k) < j
  · rw [ite_eq_left (hlt.trans h), ite_eq_left h]
    exact Nat.succ_lt_succ (hs _ _ hlt h)
  · rw [ite_eq_right h]
    split
    · rename_i h'
      have := hf _ h'
      omega
    · omega

/-- Zero padding permits a final partially filled row. -/
private def slotEntry (j : ℕ) (f : ℕ → ℕ) (u : ℕ) : ℤ :=
  if u < j then 6 * (coeff u * 2 ^ f u) else 0

private theorem slot_value (m j : ℕ) (f : ℕ → ℕ) (i k : ℕ) (hk : k < 7) :
    (3 : ℤ) ^ (k + 1) * 2 ^ slot m j f i (k + 1) ≡
      slotEntry j f (i * 7 + (7 - 1 - k)) [ZMOD (2 : ℤ) ^ (m + 1)] := by
  unfold slot slotEntry
  rw [show 7 - (k + 1) = 7 - 1 - k by omega]
  by_cases h : i * 7 + (7 - 1 - k) < j
  · have hc : coeff (i * 7 + (7 - 1 - k)) = 3 ^ k := by
      unfold coeff
      rw [show 6 - (i * 7 + (7 - 1 - k)) % 7 = k by omega]
    rw [ite_eq_left h, ite_eq_left h, hc]
    unfold Int.ModEq
    apply congrArg (fun x : ℤ => x % 2 ^ (m + 1))
    rw [pow_succ, pow_succ]
    ring
  · rw [ite_eq_right h, ite_eq_right h, Int.modEq_zero_iff_dvd]
    exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _

private theorem sum_congr_mod {n : ℕ} {x y : ℕ → ℤ} {p : ℤ}
    (h : ∀ i < n, x i ≡ y i [ZMOD p]) :
    (∑ i ∈ range n, x i) ≡ ∑ i ∈ range n, y i [ZMOD p] := by
  rw [Int.modEq_iff_dvd, ← sum_sub_distrib]
  exact dvd_sum fun i hi => (h i (mem_range.mp hi)).dvd

private theorem row_value (m j : ℕ) (f : ℕ → ℕ) (i : ℕ) :
    tail (slot m j f i) - 3 ^ 8 ≡
      ∑ k ∈ range 7, slotEntry j f (i * 7 + k) [ZMOD (2 : ℤ) ^ (m + 1)] := by
  unfold tail
  rw [add_sub_cancel_right, ← sum_range_reflect (fun k => slotEntry j f (i * 7 + k)) 7]
  exact sum_congr_mod (slot_value m j f i)

private theorem sum_rows (g : ℕ → ℤ) (s : ℕ) :
    (∑ i ∈ range s, ∑ k ∈ range 7, g (i * 7 + k)) =
      ∑ u ∈ range (s * 7), g u := by
  induction s with
  | zero => simp
  | succ s ih => rw [sum_range_succ, ih, Nat.succ_mul, sum_range_add]

private theorem sum_entries {j r : ℕ} (hjr : j ≤ r) (f : ℕ → ℕ) :
    (∑ i ∈ range (numRows r), ∑ k ∈ range 7, slotEntry j f (i * 7 + k)) =
      6 * ∑ u ∈ range j, coeff u * 2 ^ f u := by
  have hlen : j ≤ numRows r * 7 := by unfold numRows; omega
  rw [sum_rows]
  calc
    _ = ∑ u ∈ range j, slotEntry j f u := by
      symm
      refine sum_subset (range_mono hlen) ?_
      intro u _ hu
      exact ite_eq_right (fun h : u < j => hu (mem_range.mpr h))
    _ = _ := by
      rw [Finset.mul_sum]
      exact sum_congr rfl fun u hu => ite_eq_left (mem_range.mp hu)

/-- The padded rows have decreasing positive exponents and encode six times
the marked sum modulo the next power of two. -/
theorem layout : Layout := by
  intro m r j hjr w hw
  obtain ⟨f, hf, hs, rfl⟩ := hw
  refine ⟨slot m j f, ?_, ?_⟩
  · intro i _
    refine ⟨(slot_bounds hf i 1 le_rfl (by decide)).2,
      (slot_bounds hf i 7 (by decide) le_rfl).1,
      fun k _ hk => slot_decr hf hs i k hk, ?_⟩
    intro k hk
    exact (slot_bounds hf i (k + 1) (by omega) (by omega)).2
  · rw [← sum_entries hjr f]
    exact sum_congr_mod fun i _ => row_value m j f i

private theorem room {n : ℕ} (hn : Window n) :
    bits n + 7 + period < D n := by
  have h := hn.1
  unfold bits width Route.w period D
  omega

private theorem entry {L e : ℕ} {a : ℕ → ℕ} (he : e ≤ L)
    (ha : ∀ j < 7, a (j + 1) ≤ L) :
    0 ≤ (2 : ℤ) ^ e + (tail a - 3 ^ 8) ∧
      (2 : ℤ) ^ e + (tail a - 3 ^ 8) ≤ 2 ^ (L + 128) := by
  have hs : (∑ j ∈ range 7, (3 : ℤ) ^ (j + 1) * 2 ^ a (j + 1)) ≤
      7 * (3 ^ 8 * (2 : ℤ) ^ L) := by
    calc
      _ ≤ ∑ _j ∈ range 7, (3 : ℤ) ^ 8 * 2 ^ L := by
        refine sum_le_sum fun j hj => ?_
        have hj' := mem_range.mp hj
        exact mul_le_mul (pow_le_pow_right₀ (by norm_num) (by omega : j + 1 ≤ 8))
          (pow_le_pow_right₀ (by norm_num) (ha j hj')) (by positivity) (by positivity)
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_ofNat]
  have hx : (2 : ℤ) ^ e ≤ 2 ^ L := pow_le_pow_right₀ (by norm_num) he
  have hy : (1 : ℤ) ≤ 2 ^ L := one_le_pow₀ (by norm_num)
  rw [tail, add_sub_cancel_right]
  constructor
  · exact add_nonneg (by positivity) (sum_nonneg fun _ _ => by positivity)
  · rw [pow_add]
    linarith only [hs, hx, hy]

private def value (n : ℕ) (z y v : ℤ) : ℤ :=
  base n z y - 3 ^ 8 - Q * v

private theorem complete (hl : Layout) {n : ℕ} (hn : Window n)
    {z : ℤ} (hz : ¬ (3 : ℤ) ∣ z) (y : ℤ) {j r : ℕ} (hj : j ≤ r)
    {w : ℤ} (hw : Marks coeff (bits n) j w) :
    ∃ v : ℕ → ℤ,
      (∀ i < numRows r, (v i : ZMod (P n)) ∈ shifts n z y ∧
         0 ≤ value n z y (v i) ∧ value n z y (v i) ≤ (2 : ℤ) ^ (bits n + period + 200)) ∧
      (∑ i ∈ range (numRows r), value n z y (v i)) ≡
        6 * w [ZMOD (2 : ℤ) ^ (bits n + 1)] := by
  classical
  obtain ⟨a, ha, hsum⟩ := hl (bits n) r j hj w hw
  have hrow : ∀ i < numRows r, ∃ v : ℤ, (v : ZMod (P n)) ∈ shifts n z y ∧
      (0 ≤ value n z y v ∧ value n z y v ≤ (2 : ℤ) ^ (bits n + period + 200)) ∧
      (2 : ℤ) ^ (bits n + 1) ∣ value n z y v - (tail (a i) - 3 ^ 8) := by
    intro i hi
    obtain ⟨h1, hp, hm, hmax⟩ := ha i hi
    obtain ⟨e, he, he', v, hv, hmem⟩ :=
      lead_word hz y (a i) (bits n + 7) h1 hp hm (room hn)
    have hval : value n z y v = 2 ^ e + (tail (a i) - 3 ^ 8) := by
      unfold value
      rw [← hv]
      abel
    refine ⟨v, hmem, ?_, ?_⟩
    · rw [hval]
      have hb := entry (a := a i) he' (fun k hk =>
        (hmax k hk).trans (Nat.le_add_right _ _))
      exact ⟨hb.1, hb.2.trans (pow_le_pow_right₀ (by norm_num) (by omega))⟩
    · rw [hval, add_sub_cancel_right]
      exact pow_dvd_pow _ ((Nat.succ_le_succ (Nat.le_add_right _ 7)).trans he)
  choose! v hv using hrow
  refine ⟨v, fun i hi => ⟨(hv i hi).1, (hv i hi).2.1⟩, ?_⟩
  refine Int.ModEq.trans ?_ hsum
  symm
  rw [Int.modEq_iff_dvd, ← sum_sub_distrib]
  exact dvd_sum fun i hi => (hv i (mem_range.mp hi)).2.2

private theorem mem_sum {G : Type} [AddCommGroup G] [DecidableEq G]
    (T : Finset G) (v : ℕ → G) {k : ℕ} (h : ∀ i < k, v i ∈ T) :
    (∑ i ∈ range k, v i) ∈ k • T := by
  induction k with
  | zero =>
    rw [range_zero, sum_empty, zero_nsmul]
    exact zero_mem_zero
  | succ k ih =>
    rw [sum_range_succ, succ_nsmul]
    exact Finset.add_mem_add (ih fun i hi => h i (Nat.lt_succ_of_lt hi)) (h k k.lt_succ_self)

private theorem diff_bound {x y B : ℤ}
    (hx : 0 ≤ x ∧ x ≤ B) (hy : 0 ≤ y ∧ y ≤ B) :
    |x - y| ≤ B := by
  rw [abs_le]
  omega

private theorem no_marks (m : ℕ) : Marks coeff m 0 0 := by
  refine ⟨fun _ => 0, ?_, ?_, ?_⟩
  · intro i hi
    omega
  · intro i j hij hj
    omega
  · rw [range_zero, sum_empty]

/-- A zero-mark completion fixes an offset for every shorter marked layout. -/
theorem encodes (hl : Layout) {n : ℕ} (hn : Window n) {z : ℤ} (hz : ¬ (3 : ℤ) ∣ z)
    (y : ℤ) : Encodes n (shifts n z y) := by
  constructor
  · obtain ⟨v, hv, _⟩ := complete hl hn hz y (Nat.zero_le 1) (no_marks (bits n))
    exact ⟨_, (hv 0 (by norm_num [numRows])).1⟩
  intro r _hr
  obtain ⟨u, hu, hzero⟩ := complete hl hn hz y (Nat.zero_le r) (no_marks (bits n))
  refine ⟨∑ i ∈ range (numRows r), u i, ?_⟩
  intro j hj w hw
  obtain ⟨v, hv, hmarks⟩ := complete hl hn hz y hj hw
  have hid : Q * ((∑ i ∈ range (numRows r), v i) - ∑ i ∈ range (numRows r), u i) =
      (∑ i ∈ range (numRows r), value n z y (u i)) -
        ∑ i ∈ range (numRows r), value n z y (v i) := by
    rw [mul_sub, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by unfold value; rw [sub_sub_sub_cancel_left]
  refine ⟨∑ i ∈ range (numRows r), v i, ?_, ?_, ?_⟩
  · rw [Int.cast_sum]
    exact mem_sum _ _ (fun i hi => (hv i hi).1)
  · rw [hid]
    have hd := hzero.sub hmarks
    rw [mul_zero, zero_sub, ← neg_mul] at hd
    exact hd
  · rw [hid, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _i ∈ range (numRows r), (2 : ℤ) ^ (bits n + period + 200) :=
          sum_le_sum fun i hi =>
            diff_bound (hu i (mem_range.mp hi)).2 (hv i (mem_range.mp hi)).2
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]

/-- Choose the low representative of every bit difference for a common baseline.
A set bit replaces that representative by the high one. -/
private theorem unsigned {R : Type} [Ring R] [DecidableEq R] {T : Finset R}
    (z : R) {k : ℕ} (hp : ∀ i < k, z * (↑((2 : ℤ) ^ i) : R) ∈ T - T) :
    ∃ b : R, ∀ c : ℤ, 0 ≤ c → c < (2 : ℤ) ^ k → b + z * (c : R) ∈ k • T := by
  induction k with
  | zero =>
    refine ⟨0, ?_⟩
    intro c hc hlt
    rw [pow_zero] at hlt
    have hzero : c = 0 := by omega
    rw [hzero, Int.cast_zero, mul_zero, add_zero, zero_nsmul]
    exact Finset.zero_mem_zero
  | succ k ih =>
    obtain ⟨b, hb⟩ := ih (fun i hi => hp i (Nat.lt_succ_of_lt hi))
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.mem_sub.mp (hp k (Nat.lt_succ_self k))
    refine ⟨b + y, ?_⟩
    intro c hc hlt
    rw [succ_nsmul]
    by_cases h : c < (2 : ℤ) ^ k
    · rw [add_right_comm]
      exact Finset.add_mem_add (hb c hc h) hy
    have hlo : 0 ≤ c - (2 : ℤ) ^ k := sub_nonneg.mpr (le_of_not_gt h)
    have hhi : c - (2 : ℤ) ^ k < (2 : ℤ) ^ k := by
      rw [pow_succ] at hlt
      omega
    have hm := hb _ hlo hhi
    rw [Int.cast_sub, mul_sub, ← hxy] at hm
    rw [show b + y + z * (c : R) = b + (z * (c : R) - (x - y)) + x by abel]
    exact Finset.add_mem_add hm hx

/-- Reserve one copy of the bits for each sign. The unused copy contributes its
baseline, which is the same for every carry. -/
private theorem signed {R : Type} [Ring R] [DecidableEq R] {T : Finset R}
    (z : R) {k : ℕ} (hp : ∀ i < k, z * (↑((2 : ℤ) ^ i) : R) ∈ T - T) :
    ∃ b : R, ∀ c : ℤ, |c| < (2 : ℤ) ^ k → b + z * (c : R) ∈ (2 * k) • T := by
  have hn : ∀ i < k, -z * (↑((2 : ℤ) ^ i) : R) ∈ T - T := by
    intro i hi
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.mem_sub.mp (hp i hi)
    rw [neg_mul, ← hxy, neg_sub]
    exact Finset.sub_mem_sub hy hx
  obtain ⟨b, hb⟩ := unsigned z hp
  obtain ⟨d, hd⟩ := unsigned (-z) hn
  have hzero : (0 : ℤ) < 2 ^ k := by positivity
  have hb0 : b ∈ k • T := by simpa using hb 0 le_rfl hzero
  have hd0 : d ∈ k • T := by simpa using hd 0 le_rfl hzero
  refine ⟨b + d, ?_⟩
  intro c hc
  obtain ⟨hlo, hhi⟩ := abs_lt.mp hc
  rw [two_mul, add_nsmul]
  by_cases h : 0 ≤ c
  · rw [add_right_comm]
    exact Finset.add_mem_add (hb c h hhi) hd0
  have hneg := neg_lt_neg hlo
  rw [neg_neg] at hneg
  have hm := hd (-c) (neg_nonneg.mpr (le_of_not_ge h)) hneg
  rw [Int.cast_neg, neg_mul_neg] at hm
  rw [add_assoc]
  exact Finset.add_mem_add hb0 hm

private theorem repairs_mod {n : ℕ} {T : Finset (ZMod (P n))} (k : ℕ)
    (hp : ∀ t ≤ bits n + k, (2 : ZMod (P n)) ^ (t + 1) ∈ T - T) :
    ∃ b : ZMod (P n), ∀ c : ℤ, |c| < (2 : ℤ) ^ k →
      b + (2 : ZMod (P n)) ^ (bits n + 1) * (c : ZMod (P n)) ∈ (2 * k) • T := by
  apply signed
  intro i hi
  rw [Int.cast_pow, Int.cast_ofNat, ← pow_add, add_right_comm (bits n) 1 i]
  exact hp (bits n + i) (Nat.add_le_add_left hi.le _)

/-- A single translate of the signed carry interval fits in the reserved sumset. -/
theorem repairs {n : ℕ} {T : Finset (ZMod (P n))}
    (hp : ∀ t ≤ bits n + extra, (2 : ZMod (P n)) ^ (t + 1) ∈ T - T) :
    Repairs n T :=
  @repairs_mod n T extra hp

/-- Recover the missing low bit and cancel the odd ternary factor. -/
private theorem carry_dvd {m : ℕ} {s z a : ℤ}
    (hs : s ≡ (3 : ℤ) ^ 9 * z [ZMOD (2 : ℤ) ^ m])
    (ha : Q * a ≡ -6 * s [ZMOD (2 : ℤ) ^ (m + 1)]) :
    (2 : ℤ) ^ (m + 1) ∣ -2 * z - a := by
  have h := (hs.mul_left' (c := 2)).mul_left (-3)
  rw [← pow_succ', show -3 * (2 * s) = -6 * s by ring,
    show -3 * (2 * (3 ^ 9 * z)) = Q * (-2 * z) by unfold Q; ring] at h
  have hd := (ha.trans h).dvd
  rw [← mul_sub] at hd
  have hcop : IsCoprime ((2 : ℤ) ^ (m + 1)) Q := by
    unfold Q
    apply IsCoprime.pow
    exact ⟨-1, 1, by norm_num⟩
  exact hcop.dvd_of_dvd_mul_left hd

private theorem carry_scale (m p : ℕ) :
    (2 : ℤ) ^ 36 * 2 ^ (m + p + 200) < 2 ^ (m + 1) * 2 ^ (p + 300) := by
  rw [← pow_add, ← pow_add]
  exact pow_lt_pow_right₀ (by norm_num) (by omega)

/-- Count the two endpoint terms as two additional rows. -/
private theorem carry_small {n r x y : ℕ} {a c : ℤ} (hn : Window n) (hr : r ≤ bits n)
    (hx : x < 2 ^ bits n) (hy : y < 2 ^ bits n)
    (ha : |Q * a| ≤ (numRows r : ℤ) * 2 ^ (bits n + period + 200))
    (hc : -2 * ((y : ℤ) - x) - a = 2 ^ (bits n + 1) * c) :
    |c| < (2 : ℤ) ^ extra := by
  have hrows : (numRows r : ℤ) + 2 ≤ 2 ^ 36 := by
    have ht : numRows r + 2 ≤ 2 ^ 36 := by
      have hn' := hn.2
      unfold bits width Route.w at hr
      unfold numRows
      omega
    exact_mod_cast ht
  let B := (2 : ℤ) ^ (bits n + period + 200)
  have ha' : |a| ≤ (numRows r : ℤ) * B := by
    apply le_trans _ ha
    rw [abs_mul]
    exact le_mul_of_one_le_left (abs_nonneg _) (by unfold Q; norm_num)
  have hB : (2 : ℤ) ^ bits n ≤ B :=
    pow_le_pow_right₀ (by norm_num) ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  have hx' : (x : ℤ) < (2 : ℤ) ^ bits n := by exact_mod_cast hx
  have hy' : (y : ℤ) < (2 : ℤ) ^ bits n := by exact_mod_cast hy
  have hs : |-2 * ((y : ℤ) - x) - a| ≤ ((numRows r : ℤ) + 2) * B := by
    obtain ⟨hl, hu⟩ := abs_le.mp ha'
    rw [abs_le, add_mul]
    omega
  rw [hc, abs_mul, abs_of_pos (show (0 : ℤ) < 2 ^ (bits n + 1) by positivity)] at hs
  apply lt_of_mul_lt_mul_left _ (show (0 : ℤ) ≤ 2 ^ (bits n + 1) by positivity)
  exact lt_of_le_of_lt (hs.trans (mul_le_mul_of_nonneg_right hrows (by unfold B; positivity)))
    (carry_scale (bits n) period)

/-- Work at a variable correction length to avoid expanding the large sumset. -/
private theorem add_carry {n r x y : ℕ} {T : Finset (ZMod (P n))}
    {b v c : ℤ} {d : ZMod (P n)} (k : ℕ)
    (hv : (v : ZMod (P n)) ∈ numRows r • T)
    (hd : ∀ t : ℤ, |t| < (2 : ℤ) ^ k →
      d + (2 : ZMod (P n)) ^ (bits n + 1) * (t : ZMod (P n)) ∈ (2 * k) • T)
    (hc : |c| < (2 : ℤ) ^ k)
    (he : -2 * ((y : ℤ) - x) - (v - b) = 2 ^ (bits n + 1) * c) :
    pt n y - pt n x + ((b : ZMod (P n)) + d) ∈ (numRows r + 2 * k) • T := by
  have hz := congrArg (fun a : ℤ => (a : ZMod (P n))) he
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_neg, Int.cast_ofNat, Int.cast_natCast,
    Int.cast_pow] at hz
  rw [add_nsmul]
  refine Finset.mem_add.mpr ⟨_, hv, _, hd c hc, ?_⟩
  rw [← hz]
  unfold pt
  ring

-- Keep both counts symbolic while destructuring the existential witnesses.
private theorem realize_count {n : ℕ} {T : Finset (ZMod (P n))} (hn : Window n)
    (he : Encodes n T) (k : ℕ) (p : ℕ → ℕ) (hk : k = extra)
    (hp : ∀ r, p r = numRows r + 2 * k)
    (hr : ∃ d : ZMod (P n), ∀ c : ℤ, |c| < (2 : ℤ) ^ k →
      d + (2 : ZMod (P n)) ^ (bits n + 1) * (c : ZMod (P n)) ∈ (2 * k) • T) :
    T.Nonempty ∧ ∀ r ≤ bits n, ∃ b : ZMod (P n), ∀ x y : ℕ,
      x < 2 ^ bits n → y < 2 ^ bits n → Hit (bits n) r x y →
      pt n y - pt n x + b ∈ p r • T := by
  refine ⟨he.1, ?_⟩
  intro r hrows
  obtain ⟨b, hb⟩ := he.2 r hrows
  obtain ⟨d, hd⟩ := hr
  refine ⟨(b : ZMod (P n)) + d, ?_⟩
  intro x y hx hy hhit
  obtain ⟨j, hj, s, hmarks, hs⟩ := hhit
  obtain ⟨v, hv, hvmod, hvbound⟩ := hb j hj s hmarks
  obtain ⟨c, hc⟩ := carry_dvd hs hvmod
  have hsmall : |c| < (2 : ℤ) ^ k := by
    rw [hk]
    exact carry_small hn hrows hx hy hvbound hc
  rw [hp]
  exact add_carry (r := r) (b := b) (v := v) (c := c) k hv hd hsmall hc

/-- Every move lands in a single translate of the prescribed iterated sumset. -/
theorem realizes {n : ℕ} {T : Finset (ZMod (P n))} (hn : Window n)
    (he : Encodes n T) (hr : Repairs n T) : Realizes n T :=
  @realize_count n T hn he extra pay rfl (fun _ => rfl) hr

/-- For every starting unit and target digit, both signed corrections and
the seven-mark layouts can be chosen for the same family of shifts. -/
theorem realizes_shifts {n : ℕ} (hn : Window n) {z : ℤ} (hz : ¬ (3 : ℤ) ∣ z)
    (y : ℤ) : Realizes n (shifts n z y) :=
  realizes hn (encodes layout hn hz y) (repairs (correct hn hz y leading))

end NineRoute
