module

public import Level.Dyadic.Core
import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Removing the powers of two from a centered ternary frequency
-/

@[expose] public section
namespace CollatzLocal.Binary
open CollatzPosDens

private theorem split_odd {z : ℤ} (hz : z ≠ 0) :
    ∃ u : ℕ, ∃ a : ℤ, Odd a ∧ z = 2^u*a := by
  obtain ⟨u,b,ho,he⟩ := Nat.exists_eq_two_pow_mul_odd (n:=z.natAbs) (by omega)
  have hc : Odd (b:ℤ) := by exact_mod_cast ho
  have hh : |z| = 2^u*(b:ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast he
  rcases le_total 0 z with h|h
  · exact ⟨u,b,hc,by rwa [abs_of_nonneg h] at hh⟩
  · rw [abs_of_nonpos h] at hh
    exact ⟨u,-b,hc.neg,by rw [_root_.mul_neg,←hh,neg_neg]⟩

theorem center {s : ℕ} (hs : 0 < s) (x : ResidueGroup s) (hx : IsUnit x) :
    ∃ u : ℕ, ∃ a : ℤ, Odd a ∧ 2^(u+1)*|a| ≤ (3:ℤ)^s ∧ 5*u ≤ 8*s ∧
      IsUnit (a:ResidueGroup s) ∧ x = 2^u*(a:ResidueGroup s) := by
  have h0 : x.valMinAbs ≠ 0 := by
    have hi := (isResidueUnit_iff_isUnit hs x).mpr hx
    intro h
    rw [(ZMod.valMinAbs_eq_zero x).mp h] at hi
    exact hi (by simp)
  obtain ⟨u,a,ho,he⟩ := split_odd h0
  have ha : x = 2^u*(a:ResidueGroup s) := by
    have := congrArg (fun n : ℤ => (n:ResidueGroup s)) he
    simpa only [ZMod.coe_valMinAbs,Int.cast_mul,Int.cast_pow,Int.cast_ofNat] using this
  have hu : IsUnit (a:ResidueGroup s) := by
    rw [ha] at hx
    exact isUnit_of_mul_isUnit_right hx
  have h1 : 2*|x.valMinAbs| ≤ (3:ℤ)^s := by
    have hm := x.valMinAbs_mem_Ioc
    rw [Set.mem_Ioc] at hm
    push_cast at hm
    rw [← abs_of_pos (by norm_num : (0:ℤ)<2),←abs_mul,abs_le]
    omega
  rw [he, abs_mul, abs_of_pos (by positivity : (0:ℤ) < 2^u),←_root_.mul_assoc,←pow_succ'] at h1
  refine ⟨u,a,ho,h1,?_,hu,ha⟩
  have hn : a ≠ 0 := by rintro rfl; simp at ho
  have hl : (2:ℤ)^u ≤ 3^s :=
    (pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) (Nat.le_succ u)).trans
      ((le_mul_of_one_le_right (by positivity)
        (show 1 ≤ |a| by have hh := abs_pos.mpr hn; omega)).trans h1)
  have hh : (2:ℤ)^(5*u) ≤ 2^(8*s) := by
    rw [Nat.mul_comm 5, pow_mul]
    apply (pow_le_pow_left₀ (by positivity) hl 5).trans
    rw [←pow_mul,Nat.mul_comm s 5,pow_mul,pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by norm_num) _
  exact (pow_le_pow_iff_right₀ (by decide : (1:ℤ)<2)).mp hh

end CollatzLocal.Binary
end
