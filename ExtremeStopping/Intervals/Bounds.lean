import ExtremeStopping.Intervals.Growth

/-!
# Rational enclosures of the threshold
Only elementary logarithm bounds from Mathlib are used; the decimal
literals in real expressions are exact rationals.
-/

namespace Extreme
open Real Finset

private theorem log_interval (x m : ℝ) (hx : 0 < x) (n : ℕ)
    (h : let t := (x-1)/(x+1)
         |2 * (∑ i ∈ range n, t ^ (2*i+1) / (2*(i:ℝ)+1)) - m| +
           2 * (|t| ^ (2*n+1) / (1 - t^2)) ≤ 1/10^14) :
    |log x - m| ≤ 1/10^14 := by
  let t := (x-1)/(x+1)
  have hp : 0 < x+1 := by linarith
  have h1 : |t| < 1 := by
    rw [abs_lt]
    exact ⟨(lt_div_iff₀ hp).mpr (by linarith),(div_lt_iff₀ hp).mpr (by linarith)⟩
  have ha := sum_range_sub_log_div_le h1 n
  have hq : (1+t)/(1-t) = x := by
    rw [div_eq_iff (sub_pos.mpr (abs_lt.mp h1).2).ne']
    unfold t
    field_simp
    ring
  rw [hq] at ha
  dsimp only at h
  rw [abs_le]
  have hleft := (abs_le.mp ha).1
  have hright := (abs_le.mp ha).2
  have hi := (abs_le.mp (le_sub_iff_add_le.mpr h)).1
  have hj := (abs_le.mp (le_sub_iff_add_le.mpr h)).2
  unfold t at hleft hright
  constructor <;> linarith only [hleft,hright,hi,hj]

private theorem log2_bound : |log 2 - 0.69314718055995| ≤ 1/10^14 :=
  log_interval _ _ (by norm_num) 16 (by norm_num [sum_range_succ])

private theorem log3_bound : |log 3 - 1.09861228866811| ≤ 1/10^14 :=
  log_interval _ _ (by norm_num) 25 (by norm_num [sum_range_succ])

private theorem log_vlow : |log 1.641794120772 - 0.49578961996082| ≤ 1/10^14 :=
  log_interval _ _ (by norm_num) 12 (by norm_num [sum_range_succ])

private theorem log_wlow : |log 0.641794120772 - (-0.44348771087810)| ≤ 1/10^14 :=
  log_interval _ _ (by norm_num) 12 (by norm_num [sum_range_succ])

private theorem log_vhigh : |log 1.641794120773 - 0.49578961996143| ≤ 1/10^14 :=
  log_interval _ _ (by norm_num) 12 (by norm_num [sum_range_succ])

private theorem log_whigh : |log 0.641794120773 - (-0.44348771087654)| ≤ 1/10^14 :=
  log_interval _ _ (by norm_num) 12 (by norm_num [sum_range_succ])

theorem root_bounds {u : ℝ} (hu : 1 < u) (he : G u = log 3) :
    1.641794120772 < u ∧ u < 1.641794120773 := by
  have hl : G 1.641794120772 < log 3 := by
    rw [G,show (1.641794120772:ℝ)-1=0.641794120772 by norm_num]
    linarith only [(abs_le.mp log_vlow).2, (abs_le.mp log_wlow).1, (abs_le.mp log3_bound).1]
  have hh : log 3 < G 1.641794120773 := by
    rw [G,show (1.641794120773:ℝ)-1=0.641794120773 by norm_num]
    linarith only [(abs_le.mp log_vhigh).1, (abs_le.mp log_whigh).2, (abs_le.mp log3_bound).2]
  rw [←he] at hl hh
  exact ⟨strictMonoOn_G.lt_iff_lt (by norm_num : (1.641794120772:ℝ) ∈ Set.Ioi 1) hu |>.mp hl,
    strictMonoOn_G.lt_iff_lt hu (by norm_num : (1.641794120773:ℝ) ∈ Set.Ioi 1) |>.mp hh⟩

theorem coefficient_bounds {u : ℝ} (hu : 1 < u) (he : G u = log 3) :
    41.67764765 < u/(u*log 2-log 3) ∧ u/(u*log 2-log 3) < 41.67764766 := by
  have hd := sub_pos.mpr (critical_drift hu he)
  have hp := zero_lt_one.trans hu
  have h1 := mul_le_mul_of_nonneg_left (abs_le.mp log2_bound).1 hp.le
  have h2 := mul_le_mul_of_nonneg_left (abs_le.mp log2_bound).2 hp.le
  obtain ⟨hl,hh⟩ := root_bounds hu he
  rw [lt_div_iff₀ hd,div_lt_iff₀ hd]
  constructor
  · linarith only [hh,h2,(abs_le.mp log3_bound).1]
  · linarith only [hl,h1,(abs_le.mp log3_bound).2]
end Extreme
