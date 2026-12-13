import FiveTree.Weighted.Flat
import FiveTree.Quota.Quota

/-!
# From tilted mass to counts at a hard clock cutoff
-/

namespace Five.Tilt
open Real Finset Filter
open scoped Classical
noncomputable section

def budget (n l x : ℕ) := (pool n l x).filter fun w => clk w ≤ n

theorem in_budget {n l x : ℕ} {w : Word} (hl : w.length = l) (hc : clk w ≤ n)
    (h : Legal w x) : w ∈ budget n l x := by
  exact mem_filter.mpr ⟨mem_meet.mpr ⟨by rw [← hl]; exact included w hc,h⟩,hc⟩

theorem clock_bound (n l x : ℕ) : (budget n l x).card * τ^n ≤ μ n l x := by
  rw [←nsmul_eq_mul,←sum_const]
  apply le_trans _ (show (∑ w ∈ budget n l x,weight τ w) ≤ μ n l x from
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun w _ _ => (wt_pos _).le))
  exact sum_le_sum fun w hw =>
    pow_le_pow_of_le_one pos.le (by norm_num [τ]) (mem_filter.mp hw).2

theorem tilt_cancel (n : ℕ) : exp (target*n) * τ^n = 1 := by
  rw [mul_comm target,exp_nat_mul,target,exp_log (by norm_num : (0:ℝ)<6/5),
    ←mul_pow,show 6/5*τ=1 by norm_num [τ],one_pow]

theorem budget_bound {e : ℝ} (he : 0 < e) : ∀ᶠ n : ℕ in atTop,
    ∀ l ≤ n, ∀ x, ((budget n l x).card:ℝ) ≤ exp ((target+e)*n) := by
  obtain ⟨N,hN⟩ := flat he
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const he
  filter_upwards [ht.eventually (eventually_ge_atTop (log ((5:ℝ)^N)))] with n hn
  intro l hl x
  apply (mul_le_mul_iff_left₀ (pow_pos pos n)).mp
  rw [add_mul,exp_add,mul_right_comm,tilt_cancel,one_mul]
  refine (clock_bound n l x).trans ?_
  rcases le_total N l with h|h
  · exact (hN l h n x).trans (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hl) he.le))
  · refine (crude n l x).trans ((pow_le_pow_right₀ (by norm_num : (1:ℝ)≤5) h).trans ?_)
    rw [mul_comm e]
    exact (log_le_iff_le_exp (by positivity)).mp hn

end
end Five.Tilt
