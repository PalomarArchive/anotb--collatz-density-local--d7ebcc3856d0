module

public import Level.Five.SmoothWindow

/-!
# From a labeled move to an admissible noisy transition

The actual label is an allowed translate of the input. The ideal label
differs from it by a bounded multiple of B. Adding a common uniform
interval to the actual endpoints keeps the transition admissible, while
a shorter interval bounds the entropy of the ideal output.
-/

@[expose] public section
namespace FourRoute.Smooth
open Finset Real

variable {α Ω : Type*} [Fintype α] [AddCommGroup α] [Fintype Ω]

theorem transport_bound {p q : Ω → ℝ} {R : Ω → Ω → Prop} {A : Ω → Ω → ℝ}
    (ht : Transport R p q A) (hs : ∑ i, p i = 1) {T : Finset α} (hT : T.Nonempty)
    (u v : Ω → α) (B : α) {S L : ℕ} (hS : 0 < S) (hSL : S ≤ L)
    (hmove : ∀ i j, R i j → ∃ t ∈ T, ∃ k : ℕ, k + S ≤ L ∧ u i + t + k • B = v j) :
    ent (push q v) ≤ ent (convolve (push p u) (interval B L)) + capacity T (push p u) +
      (1 - (S : ℝ) / L) * log (Fintype.card α) := by
  classical
  let w := fun z : Ω × Ω => A z.1 z.2
  let X := fun z : Ω × Ω => u z.1
  let Y := fun z : Ω × Ω => v z.2
  have hw (z) : 0 ≤ w z := ht.nonneg _ _
  have hws : ∑ z, w z = 1 := by
    unfold w
    rw [Fintype.sum_prod_type]
    simp_rw [ht.row]
    exact hs
  have hchoice (z : Ω × Ω) : ∃ d : α, 0 < w z →
      d - X z ∈ T ∧ ∃ k : ℕ, k + S ≤ L ∧ d + k • B = Y z := by
    by_cases h : 0 < w z
    · obtain ⟨t, hmem, k, hk, he⟩ := hmove z.1 z.2 (ht.positive_edge h)
      exact ⟨X z + t, fun _ => ⟨by rwa [add_sub_cancel_left], k, hk, he⟩⟩
    · exact ⟨0, fun h' => (h h').elim⟩
  choose d hd using hchoice
  obtain ⟨C, hc⟩ := push_transport (R := fun x y => y - x ∈ T) hw X d
    (fun z hz => (hd z hz).1)
  have hX : push w X = push p u := push_first ht u
  have hY : push w Y = push q v := push_second ht v
  rw [hX] at hc
  have hn := noisy_push_bound hw hws d Y B hS hSL (fun z hz => (hd z hz).2)
  rw [hY] at hn
  have hu := noisy_transport_le hT hc.input_nonneg (interval_nonneg B L)
    (sum_interval B (hS.trans_le hSL)) (hc.convolve (interval_nonneg B L))
  exact hn.trans (add_le_add_left hu _)

end FourRoute.Smooth
end
