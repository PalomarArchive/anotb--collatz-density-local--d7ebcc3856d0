module

public import Level.Five.EntryPriceTransfer

/-!
# A replay of consecutive generations

Each row checks one pair of block windows, a contiguous list of bands,
both comparison charges and the two new mass bounds. The state records
the number of bands processed as well as the prefix length and radius.
-/

@[expose] public section

namespace CollatzLocal.Five.Entry

structure State where
  j : ℕ
  s : ℕ
  r : ℕ
  y : ℕ
  z : ℕ
  count : ℕ
  deriving DecidableEq

structure Row where
  x : Stage
  bs : List Band
  e : ℕ
  f : ℕ
  p : ℕ
  q : ℕ
  u : ℕ
  v : ℕ

def State.Match (s : State) : Prop := s.s = S s.j ∧ s.r = Entry.R s.j

def Row.next (a : Row) (s : State) : State :=
  ⟨a.x.j + 1, a.x.S + a.x.B, a.x.R + a.x.r, a.p, a.q, a.bs.length + s.count⟩

def Row.Tests (a : Row) (s : State) : Prop :=
  a.x.j = s.j ∧ a.x.S = s.s ∧ a.x.R = s.r ∧ a.x.Valid ∧
    Charges a.x a.bs a.e a.f ∧ Gains a.x.j s.y s.z a.e a.f a.p a.q a.u a.v

instance (a : Row) (s : State) : Decidable (a.Tests s) := by
  unfold Row.Tests
  infer_instance

def Row.OK (a : Row) (s : State) : Prop := a.Tests s ∧ Bands a.x a.x.l a.bs

inductive Chain : State → State → Prop
  | nil (s : State) : Chain s s
  | cons {s t : State} (a : Row) (h : a.OK s) (tail : Chain (a.next s) t) : Chain s t

def checkBands (x : Stage) : ℕ → List Band → Bool
  | m, [] => decide (m = x.Q)
  | m, b :: bs => decide (b.m = m ∧ b.Valid x) && checkBands x b.n bs

theorem checkBands_ok {x : Stage} {m : ℕ} {bs : List Band} :
    checkBands x m bs = true → Bands x m bs := by
  induction bs generalizing m with
  | nil => simp only [checkBands, Bands, decide_eq_true_eq, imp_self]
  | cons b bs ih =>
    simp only [checkBands, Bands, Bool.and_eq_true, decide_eq_true_eq]
    exact fun h => ⟨h.1.1, h.1.2, ih h.2⟩

def verify (t : State) : List Row → State → Bool
  | [], s => decide (s = t)
  | a :: rs, s => decide (a.Tests s) && checkBands a.x a.x.l a.bs && verify t rs (a.next s)

theorem verify_sound {t s : State} {rs : List Row} (h : verify t rs s = true) :
    Chain s t := by
  induction rs generalizing s with
  | nil =>
    have he : s = t := of_decide_eq_true h
    subst t
    exact .nil s
  | cons a rs ih =>
    simp only [verify, Bool.and_eq_true, decide_eq_true_eq] at h
    exact .cons a ⟨h.1.1, checkBands_ok h.1.2⟩ (ih h.2)

theorem Chain.trans {s t u : State} (h : Chain s t) (h' : Chain t u) : Chain s u := by
  induction h with
  | nil => exact h'
  | cons a ha _ ih => exact .cons a ha (ih h')

theorem Row.OK.start {s : State} {a : Row} (h : a.OK s) (hs : s.Match) : a.x.At := by
  obtain ⟨⟨hj, hS, hR, hv, _⟩, _⟩ := h
  apply hv.at_of_prefix
  · rw [hj, hS, hs.1]
  · rw [hj, hR, hs.2]

theorem Row.OK.finish {s : State} {a : Row} (h : a.OK s) (hs : s.Match) :
    (a.next s).Match := by
  obtain ⟨hS, hR, hb, hr, _⟩ := h.start hs
  change a.x.S + a.x.B = S (a.x.j + 1) ∧ a.x.R + a.x.r = R (a.x.j + 1)
  rw [S_next, R_next, hS, hR, hb, hr]
  exact ⟨rfl, rfl⟩

/-- Count all the bands in the consecutive partitions. -/
inductive Schedule : ℕ → ℕ → ℕ → Prop
  | nil (j : ℕ) : Schedule j j 0
  | cons {k c : ℕ} (x : Stage) (bs : List Band) (ha : x.At) (hv : x.Valid) (hb : Bands x x.l bs)
      (tail : Schedule (x.j + 1) k c) : Schedule x.j k (bs.length + c)

theorem Chain.schedule {s t : State} (h : Chain s t) (hs : s.Match) :
    t.Match ∧ ∃ c, t.count = s.count + c ∧ Schedule s.j t.j c := by
  induction h with
  | nil s => exact ⟨hs, 0, rfl, .nil s.j⟩
  | @cons s t a ha _ ih =>
    obtain ⟨ht, c, he, hc⟩ := ih (ha.finish hs)
    refine ⟨ht, a.bs.length + c, ?_, ?_⟩
    · change t.count = a.bs.length + s.count + c at he
      omega
    · rw [← ha.1.1]
      exact .cons a.x a.bs (ha.start hs) ha.1.2.2.2.1 ha.2 hc

theorem Schedule.stage {s t c : ℕ} (h : Schedule s t c) {j : ℕ} (hj : s ≤ j) (hjt : j < t) :
    ∃ (x : Stage) (bs : List Band), x.j = j ∧ x.At ∧ x.Valid ∧ Bands x x.l bs := by
  induction h with
  | nil => omega
  | cons x bs ha hv hb _ ih =>
    rcases hj.eq_or_lt with he | he
    · exact ⟨x, bs, he, ha, hv, hb⟩
    · exact ih he hjt

theorem Chain.transfer {s t : State} (h : Chain s t) (hs : s.Match)
    {M : ℕ → ℝ} (h20 : 0.62 + 0.18 * M 0 ≤ M 1) (h21 : EntryComparison M)
    (hold : Holds M s.j s.y s.z) :
    Holds M t.j t.y t.z ∧ ∀ j, s.j ≤ j → j < t.j → Enough M j := by
  induction h with
  | nil => exact ⟨hold, fun _ h₁ h₂ => False.elim ((not_lt_of_ge h₁) h₂)⟩
  | @cons s t a ha _ ih =>
    have hx := ha.start hs
    have hn := ha.finish hs
    obtain ⟨⟨hj, _, _, hv, hc, hg⟩, hb⟩ := ha
    rw [← hj] at hold
    have hnext := hold.advance h20 (hc.comparison h21 hx hv hb) hg
    obtain ⟨ht, hh⟩ := ih hn hnext
    refine ⟨ht, ?_⟩
    intro j hsj hjt
    rw [← hj] at hsj
    rcases hsj.eq_or_lt with he | he
    · rw [← he]
      exact hg.enough hnext
    · exact hh j he hjt

end CollatzLocal.Five.Entry
end
