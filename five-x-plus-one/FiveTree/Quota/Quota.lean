import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The integer quota at the mode of an exact-depth tree

Prices are measured per odd letter. A quota of growth almost
6 log(6/5) corresponds to one odd predecessor for every six days.
-/

namespace Five
open Real
noncomputable section

def target : ℝ := log (6/5)
def rate (B : ℕ) : ℝ := 6*target*B/(B+1)
def quota (B n : ℕ) : ℕ := ⌈exp (rate B*n)⌉₊

theorem target_pos : 0 < target := log_pos (by norm_num)

theorem rate_pos {B : ℕ} (hb : 0 < B) : 0 < rate B := by
  have h := target_pos
  unfold rate
  positivity

theorem rate_lt (B : ℕ) : rate B < 6*target := by
  rw [rate, div_lt_iff₀ (by positivity)]
  linarith only [target_pos]

theorem rate_bound (B : ℕ) : rate B < log 4 := by
  apply lt_trans (rate_lt B)
  have h := log_lt_log (by norm_num : (0:ℝ) < (6/5:ℝ)^6) (by norm_num : (6/5:ℝ)^6 < 4)
  simpa [log_pow,target] using h

theorem rate_large {r : ℝ} (hr : r < 6*target) : ∃ B : ℕ, 0 < B ∧ r < rate B := by
  obtain ⟨c,hc⟩ := exists_nat_gt (r/(6*target-r))
  refine ⟨c+1,by omega,?_⟩
  rw [rate,lt_div_iff₀ (by positivity)]
  have h := (div_lt_iff₀ (sub_pos.mpr hr)).mp hc
  push_cast
  linarith only [h,hr]

@[simp] theorem quota_zero (B : ℕ) : quota B 0 = 1 := by
  simp [quota]

theorem quota_lb (B n : ℕ) : exp (rate B*n) ≤ quota B n := Nat.le_ceil _

theorem quota_pos (B n : ℕ) : 0 < quota B n := by
  exact_mod_cast lt_of_lt_of_le (exp_pos _) (quota_lb B n)

theorem quota_add {B : ℕ} (_hB : 0 < B) (l n : ℕ) :
    quota B (l+n) ≤ quota B l * quota B n := by
  apply Nat.ceil_le.mpr
  rw [Nat.cast_add,mul_add,exp_add,Nat.cast_mul]
  exact mul_le_mul (quota_lb B l) (quota_lb B n) (exp_pos _).le (Nat.cast_nonneg _)

theorem quota_le_pow {B : ℕ} (_hB : 0 < B) (n : ℕ) :
    quota B n ≤ 4^n := by
  apply Nat.ceil_le.mpr
  push_cast
  rw [←exp_log (show (0:ℝ)<4^n by positivity),log_pow,exp_le_exp,mul_comm]
  exact mul_le_mul_of_nonneg_left (rate_bound B).le (Nat.cast_nonneg _)

theorem quota_log {B : ℕ} (hB : 0 < B) (n : ℕ) :
    rate B*n ≤ log (quota B n) ∧
      log (quota B n) ≤ rate B*n + log 2 := by
  have hpos : (0:ℝ)<quota B n := by exact_mod_cast quota_pos B n
  constructor
  · exact (le_log_iff_exp_le hpos).mpr (quota_lb B n)
  · apply (log_le_iff_le_exp hpos).mpr
    rw [exp_add,exp_log (by norm_num : (0:ℝ)<2)]
    have ha := Nat.ceil_lt_add_one (exp_pos (rate B*n)).le
    have hb := one_le_exp_iff.mpr (mul_nonneg (rate_pos hB).le (Nat.cast_nonneg n))
    unfold quota
    linarith only [ha,hb]

end
end Five
