module

public import Level.Five.BlockLead

/-!
# Size and scaling of the translation sets

A four-slot word determines its signed translation uniquely. Extending
every slot by the same even duration rescales that translation by a
power of two and adds a constant depending only on the output digit.
-/

@[expose] public section
namespace FourRoute

open Finset
open Route (P)

/-- The four slots each have at most D choices. -/
theorem card_shifts_le (n D : ℕ) (z y : ℤ) : (shifts n D z y).card ≤ D ^ 4 := by
  let f (p : ℕ × ℕ × ℕ × ℕ) : ZMod (P n) :=
    (((base D z y - H (row p.1 p.2.1 p.2.2.1 p.2.2.2)) / Q : ℤ) : ZMod (P n))
  let W := range D ×ˢ (range D ×ˢ (range D ×ˢ range D))
  have hs : shifts n D z y ⊆ W.image f := by
    intro t ht
    obtain ⟨v, ⟨b, hb, he⟩, hv⟩ := mem_shifts.mp ht
    refine mem_image.mpr ⟨(b 0, b 1, b 2, b 3), ?_, ?_⟩
    · obtain ⟨hl, hd⟩ := hb
      have h1 : b 1 < b 0 := hd 0 (by decide)
      have h2 : b 2 < b 1 := hd 1 (by decide)
      have h3 : b 3 < b 2 := hd 2 (by decide)
      simp only [W, mem_product, mem_range]
      omega
    · change (((base D z y - H b) / Q : ℤ) : ZMod (P n)) = t
      rw [he, Int.mul_ediv_cancel_left _ (by norm_num [Q] : Q ≠ 0), hv]
  refine (card_le_card hs).trans (card_image_le.trans_eq ?_)
  simp only [W, card_product, card_range]
  ring

theorem even_offset {h : ℕ} (hh : Even h) (y : ℤ) :
    ∃ c : ℤ, ((2 : ℤ) ^ h - 1) * y = 3 * c := by
  obtain ⟨i, hi⟩ := hh
  have hp := (show (2 : ℤ) ^ 2 ≡ 1 [ZMOD 3] by decide).pow i
  rw [one_pow, ← pow_mul, two_mul, ← hi] at hp
  exact dvd_mul_of_dvd_left hp.symm.dvd _

/-- The same offset works simultaneously for all translations. -/
theorem IsShift.extend {D h : ℕ} {z y v c : ℤ} (hv : IsShift D z y v)
    (hc : ((2 : ℤ) ^ h - 1) * y = 3 * c) :
    IsShift (D + h) z y (2 ^ h * v + c) := by
  obtain ⟨b, ⟨hl, hd⟩, he⟩ := hv
  let b' (i : ℕ) := b i + h
  have hb : Valid (D + h) b' :=
    ⟨Nat.add_lt_add_right hl _, fun j hj => Nat.add_lt_add_right (hd j hj) _⟩
  have hs : H b' = 2 ^ h * H b := by
    simp only [H, tail, b', pow_add]
    ring
  refine ⟨b', hb, ?_⟩
  rw [hs]
  unfold base Q at he ⊢
  rw [pow_add]
  linear_combination (2 : ℤ) ^ h * he + 81 * hc

theorem shifts_mono (n D h : ℕ) (z y : ℤ) (hh : Even h) :
    ∃ b : ZMod (P n), ∀ t ∈ shifts n D z y,
      (2 : ZMod (P n)) ^ h * t + b ∈ shifts n (D + h) z y := by
  obtain ⟨c, hc⟩ := even_offset hh y
  refine ⟨(c : ZMod (P n)), ?_⟩
  intro t ht
  obtain ⟨v, hv, rfl⟩ := mem_shifts.mp ht
  simpa using (hv.extend hc).mem n

end FourRoute
end
