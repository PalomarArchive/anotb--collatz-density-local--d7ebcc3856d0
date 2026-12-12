module

public import Level.Five.BlockPath
public import Level.Five.BlockRepair
public import Level.Five.BlockScale
public import Level.Five.BlockPad

/-!
# Reachability with a fixed budget

A reachability predicate applies to every positive representative of one
ternary class. A block or a run of doublings can be prepended. The final
inverse letter of exponent one puts the endpoint in the prescribed odd
target class.
-/

@[expose] public section
namespace FourRoute.Trace

open Route (P)

def Reaches (n r E : ℕ) (G : ℕ → Prop) (x : ℤ) : Prop :=
  ∀ u : ℕ, 0 < u → (u : ℤ) ≡ x [ZMOD (3 : ℤ) ^ n] →
    ∃ v : ℕ, Trace u v r E ∧ G v

variable {n r E : ℕ} {G : ℕ → Prop} {x y : ℤ}

theorem Reaches.congr (h : Reaches n r E G x) (he : x ≡ y [ZMOD (3 : ℤ) ^ n]) :
    Reaches n r E G y :=
  fun u hu hx => h u hu (hx.trans he.symm)

/-- Feed one block into a route from the preceding precision. -/
theorem reaches_link (hn : 1 ≤ n) (D r E : ℕ) (G : ℕ → Prop) :
    Link n D (Reaches n r E G) (Reaches (n + 4) (4 + r) (D + E) G) := by
  intro z y _ _ x t ht p u hu hin
  obtain ⟨v, hv, hout⟩ := block_trace hn hu x t ht hin
  obtain ⟨w, hw, hG⟩ := p v hv.pos hout
  exact ⟨w, hv.trans hw, hG⟩

/-- Pure doublings fill a common remaining budget at a fixed precision. -/
theorem Reaches.doubles {d : ℕ} (h : Reaches n r E G (2 ^ d * x)) :
    Reaches n r (d + E) G x := by
  intro u hu hx
  have p : Trace u (2 ^ d * u) 0 d := by
    simpa only [zero_add] using (Trace.refl hu).doubles d
  have he : ((2 ^ d * u : ℕ) : ℤ) ≡ 2 ^ d * x [ZMOD (3 : ℤ) ^ n] := by
    push_cast
    exact hx.mul_left _
  obtain ⟨v, hv, hG⟩ := h _ p.pos he
  exact ⟨v, by simpa only [zero_add] using p.trans hv, hG⟩

/-- The high coordinate of a doubled representative changes by an affine map.
The offset c allows an arbitrary choice of representative for the new digit. -/
theorem Reaches.doubles_coord (hn : 1 ≤ n) {d : ℕ} {z c : ℤ}
    (hc : (2 : ℤ) ^ d * y = z + 3 * c) (a : ZMod (P n))
    (h : Reaches n r E G (z + 3 * (((2 : ZMod (P n)) ^ d * a + c).val : ℤ))) :
    Reaches n r (d + E) G (y + 3 * (a.val : ℤ)) := by
  have hp : (3 : ℤ) ^ n = 3 * (P n : ℤ) := by
    unfold P
    push_cast
    rw [← pow_succ', Nat.sub_add_cancel hn]
  have he : ((2 ^ d * (a.val : ℤ) + c : ℤ) : ZMod (P n)) =
      ((((2 : ZMod (P n)) ^ d * a + c).val : ℤ) : ZMod (P n)) := by simp
  have hm := (ZMod.intCast_eq_intCast_iff _ _ (P n)).mp he
  apply Reaches.doubles
  apply h.congr
  rw [hp, mul_add, hc, show z + 3 * c + 2 ^ d * (3 * a.val) =
    z + 3 * (2 ^ d * (a.val : ℤ) + c) by ring]
  exact (hm.symm.mul_left' (c := 3)).add_left z

/-- The last letter consumes one more ternary digit. -/
theorem last_letter {q u : ℕ} (hu : 0 < u)
    (he : 2 * (u : ℤ) ≡ 3 * x + 1 [ZMOD (3 : ℤ) ^ (q + 1)]) :
    ∃ v : ℕ, Trace u v 1 1 ∧ Odd v ∧ (v : ℤ) ≡ x [ZMOD (3 : ℤ) ^ q] := by
  obtain ⟨c, hc⟩ := Int.modEq_iff_add_fac.mp he.symm
  have hd : (2 : ℤ) ^ 1 * u - 1 = 3 * (x + 3 ^ q * c) := by
    rw [pow_one, hc, pow_succ']
    ring
  obtain ⟨v, hv, ho⟩ := pred_of_dvd hu (le_refl 1) ⟨_, hd⟩
  refine ⟨v, (Trace.refl hu).letter (le_refl 1) ho hv, ho, ?_⟩
  have hv' := congrArg (Nat.cast : ℕ → ℤ) hv
  push_cast at hv'
  apply Int.ModEq.symm
  exact Int.modEq_iff_add_fac.mpr ⟨c, by linarith only [hv', hd]⟩

theorem reaches_last {q : ℕ} (G : ℕ → Prop)
    (he : 2 * y ≡ 3 * x + 1 [ZMOD (3 : ℤ) ^ (q + 1)])
    (hx : ∀ v : ℕ, Odd v → (v : ℤ) ≡ x [ZMOD (3 : ℤ) ^ q] → G v) :
    Reaches (q + 1) 1 1 G y := by
  intro u hu hy
  obtain ⟨v, hp, ho, hv⟩ := last_letter hu ((hy.mul_left 2).trans he)
  exact ⟨v, hp, hx v ho hv⟩

end FourRoute.Trace
end
