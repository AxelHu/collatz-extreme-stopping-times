import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# A submultiplicative integer quota
The exponent is a rational-rate ceiling computed entirely in naturals.
-/
namespace Extreme

def quota (B n : ℕ) : ℕ := 2 ^ ((n + (B - 1)) / B)

private theorem ceil_le_iff {B : ℕ} (hB : 0 < B) (n k : ℕ) :
    (n + (B - 1)) / B ≤ k ↔ n ≤ k * B := by
  rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hB, Nat.succ_mul]
  omega

private theorem le_ceil_mul {B : ℕ} (hB : 0 < B) (n : ℕ) :
    n ≤ ((n + (B - 1)) / B) * B :=
  (ceil_le_iff hB n _).mp le_rfl

@[simp] theorem quota_zero (B : ℕ) : quota B 0 = 1 := by
  by_cases hB : 0 < B
  · have h := (ceil_le_iff hB 0 0).mpr (Nat.zero_le _)
    rw [quota, Nat.eq_zero_of_le_zero h, pow_zero]
  · have : B = 0 := by omega
    simp [quota,this]

theorem quota_pos (B n : ℕ) : 0 < quota B n :=
  Nat.pow_pos (by decide : 0 < 2)

theorem quota_add {B : ℕ} (hB : 0 < B) (l n : ℕ) :
    quota B (l+n) ≤ quota B l * quota B n := by
  unfold quota
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  rw [ceil_le_iff hB, Nat.add_mul]
  exact Nat.add_le_add (le_ceil_mul hB l) (le_ceil_mul hB n)

theorem quota_le_pow {B : ℕ} (hB : 0 < B) (n : ℕ) : quota B n ≤ 2^n := by
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  exact (ceil_le_iff hB n _).mpr (Nat.le_mul_of_pos_right n hB)

theorem quota_mono (B : ℕ) : Monotone (quota B) := by
  intro l n h
  exact Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.div_le_div_right (Nat.add_le_add_right h _))

theorem quota_log {B : ℕ} (hB : 0 < B) (n : ℕ) :
    ((n : ℝ) / B)*Real.log 2 ≤ Real.log (quota B n) ∧
      Real.log (quota B n) ≤ ((n : ℝ)/B+1)*Real.log 2 := by
  let k := (n + (B - 1)) / B
  have hb : (0 : ℝ) < B := by exact_mod_cast hB
  have h2 := (Real.log_pos (by norm_num : (1:ℝ) < 2)).le
  have hlo : (n : ℝ) ≤ k * (B : ℝ) := by exact_mod_cast le_ceil_mul hB n
  have hhi : (k : ℝ)*B ≤ (n : ℝ) + B := by
    have h : k * B ≤ n + B := (Nat.div_mul_le_self _ _).trans
      (Nat.add_le_add_left (Nat.sub_le B 1) n)
    exact_mod_cast h
  have hl : (n : ℝ) / B ≤ k := (div_le_iff₀ hb).mpr hlo
  have hu : (k : ℝ) ≤ (n : ℝ)/B + 1 := by
    apply (sub_le_iff_le_add).mp
    apply (le_div_iff₀ hb).mpr
    linarith only [hhi]
  unfold quota
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  exact ⟨mul_le_mul_of_nonneg_right hl h2, mul_le_mul_of_nonneg_right hu h2⟩

end Extreme
