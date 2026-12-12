module

public import Level.Five.BlockLead

/-!
# Completing a block with eighteen halvings

Use three exponents of length at most four, each preserving a unit.
At least six positions remain for the last slot, enough to select any
unit modulo nine after subtracting the requested output digit.
-/

@[expose] public section
namespace FourRoute

open Route (P)

private theorem unit_cases {x : ℤ} (hx : ¬ (3 : ℤ) ∣ x) :
    x % 9 = 1 ∨ x % 9 = 2 ∨ x % 9 = 4 ∨
    x % 9 = 5 ∨ x % 9 = 7 ∨ x % 9 = 8 := by omega

private theorem unit_step {z : ℤ} (hz : ¬ (3 : ℤ) ∣ z) :
    ∃ d : ℕ, 1 ≤ d ∧ d ≤ 4 ∧ ∃ w : ℤ,
      2 ^ d * z - 1 = 3 * w ∧ ¬ (3 : ℤ) ∣ w := by
  have h : ∃ d : ℕ, 1 ≤ d ∧ d ≤ 4 ∧
      ((2 ^ d * z - 1) % 9 = 3 ∨ (2 ^ d * z - 1) % 9 = 6) := by
    rcases unit_cases hz with h | h | h | h | h | h
    · exact ⟨2, by decide, by decide, by norm_num; omega⟩
    · exact ⟨1, by decide, by decide, by norm_num; omega⟩
    · exact ⟨2, by decide, by decide, by norm_num; omega⟩
    · exact ⟨3, by decide, by decide, by norm_num; omega⟩
    · exact ⟨4, by decide, by decide, by norm_num; omega⟩
    · exact ⟨1, by decide, by decide, by norm_num; omega⟩
  obtain ⟨d, hd, hd', hm⟩ := h
  have hp : (3 : ℤ) ∣ 2 ^ d * z - 1 := by omega
  obtain ⟨w, hw⟩ := hp
  exact ⟨d, hd, hd', w, hw, by omega⟩

private theorem low_power {x : ℤ} (hx : ¬ (3 : ℤ) ∣ x) :
    ∃ b : ℕ, b ≤ 5 ∧ (2 : ℤ) ^ b ≡ x [ZMOD 9] := by
  rcases unit_cases hx with h | h | h | h | h | h
  · exact ⟨0, by decide, by unfold Int.ModEq; rw [h]; decide⟩
  · exact ⟨1, by decide, by unfold Int.ModEq; rw [h]; decide⟩
  · exact ⟨2, by decide, by unfold Int.ModEq; rw [h]; decide⟩
  · exact ⟨5, by decide, by unfold Int.ModEq; rw [h]; decide⟩
  · exact ⟨4, by decide, by unfold Int.ModEq; rw [h]; decide⟩
  · exact ⟨3, by decide, by unfold Int.ModEq; rw [h]; decide⟩

private theorem remove_one {z w : ℤ} {D d : ℕ} (h : 2 ^ d * z - 1 = 3 * w) (hd : d ≤ D) :
    2 ^ D * z - 2 ^ (D - d) = 3 * (2 ^ (D - d) * w) := by
  have hp : (2 : ℤ) ^ D = 2 ^ (D - d) * 2 ^ d := by
    rw [← pow_add, Nat.sub_add_cancel hd]
  rw [hp]
  linear_combination (2 : ℤ) ^ (D - d) * h

/-- Choose a word using the low digit data alone, for every duration at
least eighteen. The final slot can be zero. -/
theorem pad_shift {D : ℕ} (hD : 18 ≤ D) {z : ℤ} (hz : ¬ (3 : ℤ) ∣ z) (y : ℤ) :
    ∃ v : ℤ, IsShift D z y v := by
  obtain ⟨d₀, h₀, h₀', u₀, he₀, hu₀⟩ := unit_step hz
  obtain ⟨d₁, h₁, h₁', u₁, he₁, hu₁⟩ := unit_step hu₀
  obtain ⟨d₂, h₂, h₂', u₂, he₂, hu₂⟩ := unit_step hu₁
  let b₀ := D - d₀
  let b₁ := b₀ - d₁
  let b₂ := b₁ - d₂
  have hl : 6 ≤ b₂ := by unfold b₂ b₁ b₀; omega
  have hx : ¬ (3 : ℤ) ∣ 2 ^ b₂ * u₂ - 3 * y := by
    rw [dvd_sub_left (dvd_mul_right _ _)]
    intro h
    have h2 := Int.prime_three.dvd_of_dvd_pow ((Int.prime_three.dvd_or_dvd h).resolve_right hu₂)
    norm_num at h2
  obtain ⟨b₃, h₃, hc⟩ := low_power hx
  obtain ⟨v, hv⟩ := Int.modEq_iff_dvd.mp hc
  have hp₀ : 2 ^ D * z - 2 ^ b₀ = 3 * (2 ^ b₀ * u₀) := remove_one he₀ (by omega)
  have hp₁ : 2 ^ b₀ * u₀ - 2 ^ b₁ = 3 * (2 ^ b₁ * u₁) := remove_one he₁ (by omega)
  have hp₂ : 2 ^ b₁ * u₁ - 2 ^ b₂ = 3 * (2 ^ b₂ * u₂) := remove_one he₂ (by omega)
  have hword : Valid D (row b₀ b₁ b₂ b₃) := by
    apply row_valid <;> omega
  refine ⟨v, row b₀ b₁ b₂ b₃, hword, ?_⟩
  rw [base, row_H, Q]
  linear_combination hp₀ + 3 * hp₁ + 9 * hp₂ + 27 * hv

theorem shifts_nonempty (n : ℕ) {D : ℕ} (hD : 18 ≤ D) {z : ℤ}
    (hz : ¬ (3 : ℤ) ∣ z) (y : ℤ) : (shifts n D z y).Nonempty := by
  obtain ⟨v, hv⟩ := pad_shift hD hz y
  exact ⟨_, hv.mem n⟩

end FourRoute
end
