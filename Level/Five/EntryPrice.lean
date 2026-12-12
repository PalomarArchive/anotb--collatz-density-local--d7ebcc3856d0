module

public import Level.Five.EntryPriceTableA
public import Level.Five.EntryPriceTableB
public import Level.Five.EntryPriceTableC
public import Level.Five.EntryPriceTableD
public import Level.Five.EntryPriceTableE
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Certified entry masses for the precision 99652 route

The 95 comparisons end with the first extension after the reset at 2^31.
The initial selection and the analytic comparison remain explicit
hypotheses. Every band, charge and mass update is checked arithmetically.
-/

@[expose] public section

namespace CollatzLocal.Five
namespace Entry

def initial : State := ⟨0, 177241, 1263, 0, 0, 0⟩

def last : State :=
  ⟨95, 2333417028, 1363864, 146025977207493903, 998888104147749074, 1929⟩

theorem replay : Chain initial last :=
  tableA.trans (tableB.trans (tableC.trans (tableD.trans tableE)))

theorem endpoint : S 95 = 2333417028 ∧ R 95 = 1363864 := by
  have h := (replay.schedule ⟨rfl, rfl⟩).1
  exact ⟨h.1.symm, h.2.symm⟩

/-- Every band from the lower endpoint to the joint upper count is covered. -/
theorem partitions : Schedule 0 95 1929 := by
  obtain ⟨c, he, hc⟩ := (replay.schedule ⟨rfl, rfl⟩).2
  change 1929 = 0 + c at he
  rw [zero_add] at he
  subst c
  exact hc

theorem schedule (j : ℕ) (hj : j < 95) :
    ∃ (x : Stage) (bs : List Band), x.j = j ∧ x.At ∧ x.Valid ∧ Bands x x.l bs :=
  partitions.stage (Nat.zero_le j) hj

theorem early (j : ℕ) (hj : j < 95) :
    177241 ≤ S j ∧ S j < 2 ^ 31 ∧ (R j) ^ 2 ≤ 54 ^ 2 * S j ∧
    B j = (105 * S j + 999) / 1000 ∧ Root (289 * B j * (100 + j)) 2500 (r j) := by
  obtain ⟨x, _, rfl, ha, hv, _⟩ := schedule j hj
  obtain ⟨hs, hr, hb, hrad, _⟩ := ha
  obtain ⟨_, hlo, hhi, _, hsq, _, _, _, _, _, _, hw, _⟩ := hv
  rw [← hs, ← hr, ← hb, ← hrad]
  have hlen := hw.1
  have hroot := hw.2.2.1
  rw [radNum, radDen, ite_eq_left hhi, ite_eq_left hhi, ← hlen] at hroot
  rw [lengthOf, ite_eq_left hhi] at hlen
  exact ⟨hlo, hhi.trans_eq (by decide +kernel), hsq, hlen, hroot⟩

theorem reset :
    2 ^ 31 ≤ S 95 ∧ 1000000 * S 95 ≤ 1120001 * 2 ^ 31 ∧
    (R 95) ^ 2 ≤ 54 ^ 2 * S 95 ∧ B 95 = 280010044 ∧ r 95 = 72459 := by
  have hr : r 95 = 72459 := by
    rw [r, endpoint.1]
    exact (Root.nat (a := radNum 95 2333417028) (b := radDen 2333417028)
      (w := 72459) (by decide +kernel) (by decide +kernel)).symm
  rw [hr, B, endpoint.1, endpoint.2]
  decide +kernel

theorem reset_real :
    (2 : ℝ) ^ 31 ≤ S 95 ∧ (S 95 : ℝ) ≤ 1.120001 * 2 ^ 31 ∧
    (R 95 : ℝ) ≤ 54 * √(S 95 : ℝ) := by
  rw [endpoint.1, endpoint.2]
  refine ⟨by norm_num, by norm_num, ?_⟩
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  norm_num

theorem lower {M : ℕ → ℝ} (h0 : 0 ≤ M 0) (h20 : 0.62 + 0.18 * M 0 ≤ M 1)
    (h21 : EntryComparison M) :
    Holds M 95 146025977207493903 998888104147749074 ∧ ∀ j < 95, Enough M j := by
  have h := replay.transfer ⟨rfl, rfl⟩ h20 h21 (Holds.initial h0 h20)
  exact ⟨h.1, fun j hj => h.2 j (Nat.zero_le _) hj⟩

end Entry

/-- The lower mass and the ratio to the preceding mass, at every comparison. -/
theorem entry_transfer {M : ℕ → ℝ} (h0 : 0 ≤ M 0)
    (h20 : 0.62 + 0.18 * M 0 ≤ M 1) (h21 : EntryComparison M) :
    ∀ j < 95, 0.14602597 ≤ M (j + 2) ∧ 0.84170276 * M (j + 1) ≤ M (j + 2) := by
  have h := (Entry.lower h0 h20 h21).2
  intro j hj
  have hp : 0 ≤ M (j + 1) := by
    cases j with
    | zero => exact (show 0 ≤ M 1 by linarith only [h0, h20])
    | succ i => exact (Entry.scaled_nonneg _).trans (h i (by omega)).1
  obtain ⟨hy, hz⟩ := h j hj
  refine ⟨le_trans ?_ hy, le_trans (mul_le_mul_of_nonneg_right ?_ hp) hz⟩
  · norm_num [Entry.scaled, Entry.W]
  · norm_num [Entry.scaled, Entry.W]

/-- Masses at the reset and at its first extension satisfy the terminal ledger. -/
theorem entry_handoff {M : ℕ → ℝ} (h0 : 0 ≤ M 0)
    (h20 : 0.62 + 0.18 * M 0 ≤ M 1) (h21 : EntryComparison M) :
    0.14 ≤ M 96 ∧ M 95 ≤ 2 * M 96 := by
  obtain ⟨hy, hz⟩ := entry_transfer h0 h20 h21 94 (by decide)
  change 0.14602597 ≤ M 96 at hy
  change 0.84170276 * M 95 ≤ M 96 at hz
  constructor <;> linarith only [hy, hz]

end CollatzLocal.Five
end
