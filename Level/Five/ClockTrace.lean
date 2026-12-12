module

public import Level.Five.BlockTrace
public import Level.Five.Clock

/-!
# Seeding both clocks from a four-letter trace

A trace from 1 with E halvings and r odd moves gives a seed of binary
logarithm between E - 2r and E. The actual numbers of ordinary and
accelerated steps are r + E and r respectively.
-/

@[expose] public section
namespace CollatzLocal.Five

theorem clock_trace_heights {t r E : ℕ} (h : FourRoute.Trace 1 t r E)
    (he : 2 * r ≤ E) :
    (E : ℝ) - 2 * r ≤ Real.logb 2 t ∧ Real.logb 2 t ≤ E := by
  have ht : (0 : ℝ) < t := by exact_mod_cast h.pos
  have hl := h.lower he
  have hu := h.bounds.2
  rw [mul_one] at hl hu
  have hl' : (2 : ℝ) ^ (E - 2 * r) ≤ t := by exact_mod_cast hl
  have hu' : (t : ℝ) ≤ 2 ^ E := by exact_mod_cast hu
  have lo := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hl'
  have hi := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) ht hu'
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one, Nat.cast_sub he] at lo
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hi
  push_cast at lo
  exact ⟨lo, hi⟩

theorem clockSeed_of_trace {t r E : ℕ} (ht : Odd t) (h : FourRoute.Trace 1 t r E)
    (hlo : 820000000 + 2 * r ≤ E) (hhi : E ≤ 4225000000) (hr : r ≤ 50000000) :
    ClockSeed t r (r + E) := by
  obtain ⟨lo, hi⟩ := clock_trace_heights h (by omega)
  have hl : 820000000 + 2 * (r : ℝ) ≤ E := by exact_mod_cast hlo
  have hu : (E : ℝ) ≤ 4225000000 := by exact_mod_cast hhi
  refine ⟨ht, by linarith only [lo, hl], hi.trans hu, hr, ?_, h.ordinary, h.accel odd_one ht⟩
  push_cast
  linarith only [lo]

/-- The trace costs of the 99652 route satisfy (25). -/
theorem clockSeed_99652 {t : ℕ} (ht : Odd t) (h : FourRoute.Trace 1 t 5791673 3752023969) :
    ClockSeed t 5791673 (5791673 + 3752023969) :=
  clockSeed_of_trace ht h (by norm_num) (by norm_num) (by norm_num)

/-- The sharper lower bound allows one count restriction at every short scale. -/
theorem clockSeed_99652_tall {t : ℕ} (h : FourRoute.Trace 1 t 5791673 3752023969) :
    3740000000 ≤ Real.logb 2 t :=
  le_trans (by norm_num) (clock_trace_heights h (by norm_num)).1

end CollatzLocal.Five
end
