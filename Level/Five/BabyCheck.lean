module

public import Level.Five.BabyPhases

/-!
# A finite certificate for one character

A row records the unexited masses, indexed by the count before the
next bit. Each exit costs half the last entry's magnitude. One update
charges 1000 units per coordinate before halving. At the final cut we
pay all the surviving masses in full. Prices are in units of 1/(2D).
-/

@[expose] public section

namespace CollatzLocal.Five.Baby

abbrev Row := List Point

def entry (r : Row) (i : ℕ) : Point := r[i]?.getD origin

def prior (r : Row) (i : ℕ) : Point := if i = 0 then origin else entry r (i - 1)

/-- The representative a denotes the negative of the input numerator. -/
def index (d a t i : ℕ) : ℕ := (3 ^ (4 - d) * (3 ^ i * (a * 41 ^ (t + 1)))) % 81

def rowCheck (d : ℕ) (r : Row) : Bool := checkTo (fun i => decide (entry r i).Valid) d

def stepCheck (d a t : ℕ) (r q : Row) : Bool :=
  checkTo (fun i => decide (Residual 2 (entry r i)
    (phase (index d a t (i - 1))) (prior r i) (entry q i))) d

def verify (d a : ℕ) : ℕ → Row → List Row → Bool
  | _, r, [] => rowCheck d r
  | t, r, q :: rs => rowCheck d r && stepCheck d a t r q && verify d a (t + 1) q rs

def radiusSum (r : Row) : ℕ → ℕ
  | 0 => 0
  | n + 1 => radiusSum r n + (entry r n).b

def bill (d : ℕ) : Row → List Row → ℕ
  | r, [] => 2 * radiusSum r d
  | r, q :: rs => (entry r (d - 1)).b + d * 1000 + bill d q rs

def budget (d : ℕ) : ℕ :=
  if d = 2 then 132000000 else if d = 3 then 90000000 else 60000000

def certificate (d a : ℕ) (rs : List Row) : Bool :=
  verify d a 0 [start] rs && decide (bill d [start] rs ≤ budget d)

def Certified (d a : ℕ) : Prop := ∃ rs, certificate d a rs = true

def band (d : ℕ) : ℕ → List (List Row) → Bool
  | _, [] => true
  | lo, rs :: tail => (decide (lo % 3 = 0) || certificate d lo rs) && band d (lo + 1) tail

def Covers (d lo hi : ℕ) : Prop :=
  ∀ a, lo ≤ a → a < hi → ¬ 3 ∣ a → Certified d a

theorem band_sound {d lo hi : ℕ} {rs : List (List Row)}
    (hlen : lo + rs.length = hi) (h : band d lo rs = true) : Covers d lo hi := by
  intro a h₁ h₂ hu
  induction rs generalizing lo with
  | nil => rw [List.length_nil] at hlen; omega
  | cons r rs ih =>
    rw [List.length_cons] at hlen
    rw [band, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases Nat.eq_or_lt_of_le h₁ with rfl | h₁
    · exact ⟨r, h.1.resolve_left (fun hz => hu (Nat.dvd_of_mod_eq_zero hz))⟩
    · exact ih (lo := lo + 1) (by omega) h.2 h₁

theorem Covers.append {d i j k : ℕ} (h : Covers d i j) (h' : Covers d j k) :
    Covers d i k := by
  intro a ha hb hu
  rcases Nat.lt_or_ge a j with h₁ | h₁
  · exact h a ha h₁ hu
  · exact h' a h₁ hb hu

end CollatzLocal.Five.Baby
end
