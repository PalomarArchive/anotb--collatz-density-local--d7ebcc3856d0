module

public import Level.Route.MPair
public import Level.Route.MPetridis

/-! # Twenty-letter inverse blocks and their binary moments -/

@[expose] public section
namespace ShortRoute

open Finset
open scoped Pointwise
open Route (P w width bits fiber fiber_compl loss)
open Route.Moment (Marks pt lifts volume)
open Real

def extra : ℕ := 2 * 3 ^ 20 + 1000000

def period : ℕ := 2 * 3 ^ 20
def Q : ℤ := 3 ^ 21

def Valid (n : ℕ) (b : ℕ → ℕ) : Prop :=
  b 0 < 4 * n ∧ 0 < b 18 ∧ ∀ j < 18, b (j + 1) < b j

def tail (b : ℕ → ℕ) : ℤ :=
  (∑ j ∈ range 18, (3 : ℤ) ^ (j + 1) * 2 ^ b (j + 1)) + 3 ^ 19

def H (b : ℕ → ℕ) : ℤ := 2 ^ b 0 + tail b
def base (n : ℕ) (z y : ℤ) : ℤ := 2 ^ (4 * n) * z - 3 ^ 20 * y

noncomputable def shifts (n : ℕ) (z y : ℤ) : Finset (ZMod (P n)) := by
  classical
  exact univ.filter (fun t => ∃ (b : ℕ → ℕ) (v : ℤ),
    Valid n b ∧ base n z y - H b = Q * v ∧ (v : ZMod (P n)) = t)

theorem mem_shifts {n : ℕ} {z y : ℤ} {t : ZMod (P n)} :
    t ∈ shifts n z y ↔ ∃ (b : ℕ → ℕ) (v : ℤ),
      Valid n b ∧ base n z y - H b = Q * v ∧ (v : ZMod (P n)) = t := by
  classical
  simp [shifts]

def Routes (q : ℕ) (a : ℤ) (i : ℕ) (x : ℤ) : Prop :=
  ∀ u : ℕ, Odd u → (u : ℤ) ≡ x [ZMOD (3 : ℤ) ^ (q + 20 * i)] →
    ∃ t : ℕ, Odd t ∧ collatzAccel^[20 * i] t = u ∧ (t : ℤ) ≡ a [ZMOD (3 : ℤ) ^ q] ∧
      2 ^ (100000 * i) * u ≤ t ∧ t ≤ 2 ^ (4 * i * (q + 20 * i)) * u

def Link (n : ℕ) (p r : ℤ → Prop) : Prop :=
  ∀ (z y : ℤ), ¬ (3 : ℤ) ∣ z → ¬ (3 : ℤ) ∣ y →
    ∀ (u t : ZMod (P n)), t ∈ shifts n z y →
      p (y + 3 * (((2 : ZMod (P n)) ^ (4 * n) * u + t).val : ℤ)) → r (z + Q * (u.val : ℤ))

def AllRoutes (q i : ℕ) : Prop :=
  ∀ a : ℤ, ¬ (3 : ℤ) ∣ a → Routes q a i 1

noncomputable def slice (n : ℕ) (p : ℤ → Prop) (z : ℤ) : Finset (ZMod (P n)) := by
  classical
  exact univ.filter fun u => p (z + Q * (u.val : ℤ))

lemma P_next {n : ℕ} (hn : 1 ≤ n) : P (n + 20) = 3 ^ 20 * P n := by
  unfold P
  rw [show n + 20 - 1 = 20 + (n - 1) by omega, pow_add]

open Classical in
private theorem count_representatives (m : ℕ) [NeZero m] (p : ℤ → Prop) (y d : ℤ) :
    (univ.filter fun u : ZMod m => p (y + d * (u.val : ℤ))).card =
      ∑ i ∈ range m, if p (y + d * (i : ℤ)) then 1 else 0 := by
  rw [card_filter]
  refine sum_bij (fun u _ => u.val) (fun u _ => mem_range.mpr u.val_lt) ?_ ?_ ?_
  · exact fun _ _ _ _ h => ZMod.val_injective m h
  · intro i hi
    exact ⟨(i : ZMod m), mem_univ _, ZMod.val_natCast_of_lt (mem_range.mp hi)⟩
  · exact fun _ _ => rfl

private theorem sum_digit_blocks (a b : ℕ) (f : ℕ → ℕ) :
    ∑ i ∈ range (a * b), f i = ∑ r ∈ range a, ∑ k ∈ range b, f (a * k + r) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.mul_succ, sum_range_add, ih]
    simp only [sum_range_succ, sum_add_distrib]

theorem fiber_count {n : ℕ} (hn : 1 ≤ n) (p : ℤ → Prop) (y : ℤ) :
    (fiber (n + 20) p y).card =
      ∑ r ∈ range (3 ^ 20), (slice n p (y + 3 * (r : ℤ))).card := by
  classical
  unfold fiber slice
  rw [count_representatives, P_next hn, sum_digit_blocks]
  refine sum_congr rfl fun r _ => ?_
  rw [count_representatives]
  refine sum_congr rfl fun k _ => ?_
  have h : y + 3 * ((↑(3 ^ 20 * k + r : ℕ)) : ℤ) =
      y + 3 * (r : ℤ) + Q * (k : ℤ) := by
    unfold Q
    push_cast
    ring
  rw [h]

private lemma scale_bijective (n : ℕ) :
    Function.Bijective ((2 : ZMod (P n)) ^ (4 * n) * ·) := by
  have h : IsUnit (2 : ZMod (P n)) := by
    have hc : Nat.Coprime 2 (P n) := by
      unfold P
      exact Nat.Coprime.pow_right _ (by norm_num)
    simpa using (ZMod.isUnit_iff_coprime 2 (P n)).2 hc
  exact IsUnit.isUnit_iff_mulLeft_bijective.mp (h.pow _)

private lemma fiber_at {n : ℕ} {p : ℤ → Prop} {y : ℤ} {u : ZMod (P n)} :
    u ∈ fiber n p y ↔ p (y + 3 * (u.val : ℤ)) := by
  classical
  simp [fiber]

private lemma slice_at {n : ℕ} {r : ℤ → Prop} {z : ℤ} {u : ZMod (P n)} :
    u ∈ slice n r z ↔ r (z + Q * (u.val : ℤ)) := by
  classical
  simp [slice]

/-- Every difference of a source fiber element and an allowed shift is
the rescaled coordinate of a reachable slice element. -/
lemma forward_sum {n : ℕ} {p r : ℤ → Prop} {z y : ℤ} (h : Link n p r)
    (hz : ¬ (3 : ℤ) ∣ z) (hy : ¬ (3 : ℤ) ∣ y) :
    (fiber n p y + (-shifts n z y)).card ≤ (slice n r z).card := by
  classical
  rw [← card_image_of_injective (slice n r z) (scale_bijective n).1]
  apply card_le_card
  intro v hv
  obtain ⟨x, hx, s, hs, rfl⟩ := Finset.mem_add.mp hv
  obtain ⟨t, ht, rfl⟩ := Finset.mem_neg.mp hs
  obtain ⟨u, hu⟩ := (scale_bijective n).2 (x + -t)
  change (2 : ZMod (P n)) ^ (4 * n) * u = x + -t at hu
  refine mem_image.mpr ⟨u, ?_, hu⟩
  refine slice_at.mpr (h z y hz hy u t ht ?_)
  rw [hu, add_assoc, neg_add_cancel, add_zero]
  exact fiber_at.mp hx

/-- The same rescaling sends a missed slice into the complement of the
source fiber for every allowed shift. -/
lemma back_sum {n : ℕ} {p r : ℤ → Prop} {z y : ℤ} (h : Link n p r)
    (hz : ¬ (3 : ℤ) ∣ z) (hy : ¬ (3 : ℤ) ∣ y) :
    ∃ A : Finset (ZMod (P n)), A.card = (slice n (fun x => ¬ r x) z).card ∧
      (A + shifts n z y).card ≤ (fiber n (fun x => ¬ p x) y).card := by
  classical
  refine ⟨(slice n (fun x => ¬ r x) z).image ((2 : ZMod (P n)) ^ (4 * n) * ·),
    card_image_of_injective _ (scale_bijective n).1, card_le_card ?_⟩
  intro v hv
  obtain ⟨s, hs, t, ht, rfl⟩ := Finset.mem_add.mp hv
  obtain ⟨u, hu, rfl⟩ := mem_image.mp hs
  refine fiber_at.mpr (fun hp => ?_)
  exact (slice_at.mp hu) (h z y hz hy u t ht hp)

private lemma unit_shift {y : ℤ} (hy : ¬ (3 : ℤ) ∣ y) (r : ℕ) :
    ¬ (3 : ℤ) ∣ y + 3 * (r : ℤ) :=
  fun h => hy ((dvd_add_left (dvd_mul_right (3 : ℤ) (r : ℤ))).mp h)

theorem small_slice {n : ℕ} (hn : 1 ≤ n) (p : ℤ → Prop) {y : ℤ} (hy : ¬ (3 : ℤ) ∣ y) :
    ∃ z : ℤ, ¬ (3 : ℤ) ∣ z ∧ (slice n p z).card * 3 ^ 20 ≤ (fiber (n + 20) p y).card := by
  let f (r : ℕ) := (slice n p (y + 3 * (r : ℤ))).card
  obtain ⟨r, _, hr⟩ := exists_min_image (range (3 ^ 20)) f ⟨0, mem_range.mpr (by positivity)⟩
  refine ⟨y + 3 * (r : ℤ), unit_shift hy r, ?_⟩
  rw [fiber_count hn, Nat.mul_comm]
  simpa only [card_range, smul_eq_mul] using card_nsmul_le_sum _ f (f r) hr

theorem large_slice {n : ℕ} (hn : 1 ≤ n) (p : ℤ → Prop) {y : ℤ} (hy : ¬ (3 : ℤ) ∣ y) :
    ∃ z : ℤ, ¬ (3 : ℤ) ∣ z ∧ (slice n p z).card * 3 ^ 20 ≥ (fiber (n + 20) p y).card := by
  let f (r : ℕ) := (slice n p (y + 3 * (r : ℤ))).card
  obtain ⟨r, _, hr⟩ := exists_max_image (range (3 ^ 20)) f ⟨0, mem_range.mpr (by positivity)⟩
  refine ⟨y + 3 * (r : ℤ), unit_shift hy r, ?_⟩
  rw [fiber_count hn, Nat.mul_comm]
  simpa only [card_range, smul_eq_mul] using sum_le_card_nsmul _ f (f r) hr

def Window (n : ℕ) : Prop := 2^57 ≤ n ∧ n ≤ 2^66

def coeff (i : ℕ) : ℤ := 3 ^ (17 - i % 18)

def Hit (m r x y : ℕ) : Prop :=
  ∃ j ≤ r, ∃ w : ℤ, Marks coeff m j w ∧
    w ≡ (3 : ℤ)^20 * ((y : ℤ) - x) [ZMOD (2 : ℤ)^m]

noncomputable def dest (m : ℕ) (X : Finset ℕ) (r : ℕ) : Finset ℕ := by
  classical
  exact (range (2^m)).filter fun y => ∃ x ∈ X, Hit m r x y

def numRows (r : ℕ) : ℕ := (r + 17) / 18

def pay (r : ℕ) : ℕ := numRows r + 2 * extra

def Encodes (n : ℕ) (T : Finset (ZMod (P n))) : Prop :=
  T.Nonempty ∧ ∀ r ≤ bits n, ∃ b : ℤ, ∀ j ≤ r, ∀ w : ℤ, Marks coeff (bits n) j w →
    ∃ v : ℤ, (v : ZMod (P n)) ∈ numRows r • T ∧
      Q * (v - b) ≡ -6 * w [ZMOD (2 : ℤ)^(bits n + 1)] ∧
      |Q * (v - b)| ≤ (numRows r : ℤ) * 2^(bits n + period + 200)

def Repairs (n : ℕ) (T : Finset (ZMod (P n))) : Prop :=
  ∃ b : ZMod (P n), ∀ c : ℤ, |c| < (2 : ℤ)^extra →
    b + (2 : ZMod (P n))^(bits n + 1) * (c : ZMod (P n)) ∈ (2 * extra) • T

def Realizes (n : ℕ) (T : Finset (ZMod (P n))) : Prop :=
  T.Nonempty ∧ ∀ r ≤ bits n, ∃ b : ZMod (P n), ∀ x y : ℕ,
    x < 2^bits n → y < 2^bits n → Hit (bits n) r x y →
    pt n y - pt n x + b ∈ pay r • T

def Lower : Prop :=
  ∀ (m : ℕ) (X : Finset ℕ), X ⊆ range (2^m) →
    ∀ (t : ℝ), 0 < t → ∀ (F : ℕ → ℝ), (∀ y < 2^m, 0 ≤ F y) →
    (∀ x ∈ X, ∀ y < 2^m, ∀ r ≤ m, Hit m r x y → exp (-t * r) ≤ F y) →
    sqrt (volume m X) * exp (-(m : ℝ) * t^2 / 8) ≤
      (∑ y ∈ range (2^m), F y) / 2^m

def Upper : Prop :=
  ∀ (m : ℕ) (X : Finset ℕ) (t g B : ℝ), 0 < t → 0 ≤ g → 0 ≤ B →
    g ≤ 18 * t * (44 / 45) →
    (∀ r ≤ m, volume m (dest m X r) ≤ B * exp (g * r / 18)) →
    ∃ F : ℕ → ℝ, (∀ y < 2^m, 0 ≤ F y) ∧
      (∀ x ∈ X, ∀ y < 2^m, ∀ r ≤ m, Hit m r x y → exp (-t * r) ≤ F y) ∧
      (∑ y ∈ range (2^m), F y) / 2^m ≤ B * exp (45 * g / (18 * t))

def LiftBounds : Prop := ∀ (n : ℕ), Window n → ∀ A : Finset (ZMod (P n)),
    999 / 1000 * ((A.card : ℝ) / P n) ≤ volume (bits n) (lifts n A) ∧
    volume (bits n) (lifts n A) ≤ 1001 / 1000 * ((A.card : ℝ) / P n)

def CostBound : Prop :=
  ∀ (n : ℕ), Window n → ∀ (X : Finset ℕ), X ⊆ range (2^bits n) →
    ∀ d g : ℝ, 1/2 ≤ d → 0 ≤ g →
    999/1000 * exp (-d) ≤ volume (bits n) X →
    (∀ r ≤ bits n, volume (bits n) (dest (bits n) X r) ≤
      (1001/1000 * exp (-d) * exp (g * (2 * (extra : ℝ) + 1))) * exp (g * r / 18)) →
    (132 / 5) * sqrt d / sqrt n ≤ g ∨ d / 2^40 ≤ g

noncomputable def phi (d : ℝ) : ℝ := sqrt d + 2^16 * log d

def Grows (n : ℕ) (T : Finset (ZMod (P n))) : Prop :=
  T.Nonempty ∧ ∀ A : Finset (ZMod (P n)), A.Nonempty →
    1/2 ≤ loss n (A + T).card →
    phi (loss n (A + T).card) + (66 / 5) / sqrt n ≤ phi (loss n A.card)

def Each (n : ℕ) : Prop := ∀ z y : ℤ, ¬ (3 : ℤ) ∣ z →
  Grows n (shifts n z y) ∧ Grows n (-(shifts n z y))

def Drops (n k m l : ℕ) : Prop :=
  loss m l ≤ loss n k ∧ (1/2 ≤ loss m l →
   phi (loss m l) + (66 / 5 : ℝ)/sqrt (min n m) ≤ phi (loss n k))

def StepBounds : Prop :=
  ∀ {n : ℕ} {p r : ℤ → Prop}, Window n → Each n → Link n p r →
    ∀ {y z : ℤ}, ¬ (3 : ℤ) ∣ y → ¬ (3 : ℤ) ∣ z →
    ((fiber n p y).Nonempty →
      (fiber (n+20) r z).Nonempty ∧
      Drops n (fiber n p y).card (n+20) (fiber (n+20) r z).card) ∧
    ((fiber (n+20) (fun x => ¬ r x) z).Nonempty →
      (fiber n (fun x => ¬ p x) y).Nonempty ∧
      Drops (n+20) (fiber (n+20) (fun x => ¬ r x) z).card n
        (fiber n (fun x => ¬ p x) y).card)

def Endpoint (q : ℕ) : Prop :=
  let r := q + 20 * (3 * q / 20)
  let u := q + 20 * (6 * q)
  phi (log (P q : ℝ)) < phi (1/2) + (33/25) * (sqrt r - sqrt q) ∧
  phi (log (P u : ℝ)) < phi (1/2) + (33/25) * (sqrt u - sqrt r)

theorem phi_mono {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : phi a ≤ phi b :=
  add_le_add (sqrt_le_sqrt hab)
    (mul_le_mul_of_nonneg_left (log_le_log ha hab) (by positivity))

def Layout : Prop :=
  ∀ (m r j : ℕ), j ≤ r → ∀ w : ℤ, Marks coeff m j w →
    ∃ b : ℕ → ℕ → ℕ,
    (∀ i < numRows r,
      b i 1 ≤ m + 18 ∧ 0 < b i 18 ∧
      (∀ k : ℕ, 1 ≤ k → k < 18 → b i (k+1) < b i k) ∧
      ∀ k < 18, b i (k + 1) ≤ m + 18) ∧
    (∑ i ∈ range (numRows r), (tail (b i) - 3^19)) ≡
      6*w [ZMOD (2 : ℤ)^(m + 1)]

end ShortRoute
