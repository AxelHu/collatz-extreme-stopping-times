import ExtremeStopping.Intervals.Step
import Mathlib.Data.Int.ModEq
import ExtremeStopping.Inverse.Lift

/-! Bounded positive exponents realizing every unit modulo a power of three. -/

namespace Extreme.Classes

private lemma has_key {z : ℤ} (hz : ¬ 3 ∣ z) :
    ∃ e : Fin 2, (2:ℤ)^(1+e.val)*z ≡ 1 [ZMOD 3] := by
  have he : z%3=1 ∨ z%3=2 := by omega
  rcases he with he|he
  · exact ⟨1,by norm_num [Int.ModEq]; omega⟩
  · exact ⟨0,by norm_num [Int.ModEq]; omega⟩

lemma four_lift_int (r : ℕ) (z : ℤ) (hz : z ≡ 1 [ZMOD 3]) :
    ∃ k : ℕ, k < 3^r ∧ (4:ℤ)^k ≡ z [ZMOD 3^(r+1)] := by
  let a := (z % 3^(r+1)).toNat
  have ha : (a:ℤ) ≡ z [ZMOD 3^(r+1)] := by
    unfold a
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))]
    exact Int.mod_modEq _ _
  have hm : a ≡ 1 [MOD 3] := by
    rw [← Int.natCast_modEq_iff]
    push_cast
    exact (ha.of_dvd (dvd_pow_self 3 (by omega))).trans hz
  obtain ⟨k,hk,h⟩ := lift_residue (r:=r) hm
  refine ⟨k,hk,Int.ModEq.trans ?_ ha⟩
  rw [← Int.natCast_modEq_iff] at h
  push_cast at h
  exact h

theorem two_lift_int (r : ℕ) (z : ℤ) (hz : ¬ 3 ∣ z) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 4 * 3^(r+1) ∧
      (2:ℤ)^j ≡ z [ZMOD 3^(r+2)] := by
  obtain ⟨e,he⟩ := has_key hz
  obtain ⟨k,hk,h⟩ := four_lift_int (r+1) _ he
  let s := 2*3^(r+1)
  have hs : 1 + e.val < s := by
    have h3 : 1 ≤ 3^r := Nat.one_le_pow _ _ (by decide)
    unfold s
    rw [pow_succ]
    omega
  have ho : (2:ℤ)^s ≡ 1 [ZMOD 3^(r+2)] := by
    have hw := Int.natCast_modEq_iff.mpr (lift_order (r+1))
    push_cast at hw
    exact hw
  let a := s-(1+e.val)
  have ha : a + (1+e.val) = s := Nat.sub_add_cancel hs.le
  refine ⟨a+2*k,by unfold a; omega,by unfold a s; omega,?_⟩
  rw [pow_add (2:ℤ), pow_mul (2:ℤ),show (2:ℤ)^2=4 by decide]
  refine (h.mul_left _).trans ?_
  rw [← mul_assoc,← pow_add,ha]
  simpa using ho.mul_right z

/-- A unit remains a unit after any number of doublings. -/
lemma pow_two_unit {z : ℤ} (hz : ¬ 3 ∣ z) (n : ℕ) : ¬ 3 ∣ 2^n*z := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [pow_succ',mul_assoc]
    rintro ⟨k,hk⟩
    exact ih ⟨2^n*z-k, by omega⟩

end Extreme.Classes
