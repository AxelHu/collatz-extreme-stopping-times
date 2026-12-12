import ExtremeStopping.Tables.Book
import ExtremeStopping.Inverse.Join

/-!
# Clipped log density as a price

The absolute gain of a positive density could be small yet have an
arbitrarily large logarithm. We only charge *positive* increments of
log(max 1 F); their mean under a uniform next block is bounded by 1.
-/

namespace Extreme
open CollatzEntropyBlock Real Finset Filter
open scoped Classical
noncomputable section

def topLog (x : ℝ) := log (max 1 x)

theorem topLog_nn (x : ℝ) : 0 ≤ topLog x := log_nonneg (le_max_left _ _)

theorem topLog_upper {x a : ℝ} (ha : 0 ≤ a) (hx : x ≤ exp a) :
    topLog x ≤ a := by
  rw [topLog,log_le_iff_le_exp (by positivity)]
  exact max_le (one_le_exp_iff.mpr ha) hx

theorem topLog_lower {x a : ℝ} (ha : 0 < a) (hx : a ≤ topLog x) :
    exp a ≤ x := by
  rw [topLog,le_log_iff_exp_le (by positivity)] at hx
  exact (le_max_iff.mp hx).resolve_left (not_le.mpr (one_lt_exp_iff.mpr ha))

theorem topLog_to_exp {x a : ℝ} (h : topLog x ≤ a) : x ≤ exp a := by
  rw [topLog,log_le_iff_le_exp (by positivity)] at h
  exact (le_max_right _ _).trans h

theorem topLog_gain {x y a : ℝ} (ha : 0 ≤ a) (h : y ≤ x * exp a) :
    max 0 (topLog y - topLog x) ≤ a := by
  have hx : max 1 x > 0 := by positivity
  refine max_le ha (sub_le_iff_le_add'.mpr ?_)
  apply topLog_upper (add_nonneg (topLog_nn _) ha)
  rw [exp_add,topLog,exp_log hx]
  exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (exp_pos _).le)

theorem topLog_mean {x y : ℝ} (hy : 0 ≤ y) :
    max 0 (topLog y - topLog x) ≤ y / max 1 x := by
  have hx : max 1 x > 0 := by positivity
  refine max_le (by positivity) ?_
  by_cases h : 1 ≤ y
  · have hy' := lt_of_lt_of_le zero_lt_one h
    rw [topLog,max_eq_right h,topLog,←log_div hy'.ne' hx.ne']
    exact (log_le_sub_one_of_pos (div_pos hy' hx)).trans (sub_le_self _ zero_le_one)
  · rw [show topLog y = 0 by rw [topLog,max_eq_left (le_of_not_ge h),log_one]]
    exact (sub_nonpos.mpr (topLog_nn _)).trans (by positivity)

namespace Book
variable {d M L : ℕ} (t : Book d M L)

theorem density_sum (hM : 0 < M) (b m x : ℕ) :
    (∑ y : Block (d*m), density t (b+m) (x+3^(d*b)*y.val)) =
       Fintype.card (Block (d*m)) * density t b x := by
  have hp := pow_pos (factor_pos d hM) b
  apply (mul_right_cancel₀ hp.ne')
  rw [sum_mul, mul_assoc, show density t b x = count t b x / factor d M ^ b from rfl,div_mul_cancel₀ _ hp.ne']
  simp_rw [density_add t hM]
  rw [sum_comm]
  have h (w : Word) :
      ∑ y : Block (d*m), density (tail t b) m (residual x w y).val =
      Fintype.card (Block (d*m)) := by
    exact (Equiv.sum_comp (residualEquiv x w) (fun y : Block (d*m) =>
      density (tail t b) m y.val)).trans (density_mass _ hM _)
  simp_rw [h]
  rw [sum_const,nsmul_eq_mul,mul_comm,count]

theorem density_cap (hM : 0 < M) (b m x : ℕ) (y : Block (d*m))
    {A : ℝ} (h : ∀ z, density (tail t b) m z ≤ A) :
    density t (b+m) (x+3^(d*b)*y.val) ≤ density t b x * A := by
  have hp := pow_pos (factor_pos d hM) b
  apply (mul_le_mul_iff_left₀ hp).mp
  rw [density_add t hM,mul_right_comm,show density t b x = count t b x / factor d M ^ b from rfl,div_mul_cancel₀ _ hp.ne',count,
    ←nsmul_eq_mul, ←sum_const]
  exact sum_le_sum (fun w _ => h _)

theorem density_step (hM : 0 < M) (b x : ℕ) :
    density t (b+1) x ≤ density t b x * (3:ℝ)^d := by
  have hp := factor_pos d hM
  rw [density,pow_succ,density,div_le_iff₀ (by positivity)]
  refine (count_step_bound t b x).trans ?_
  have h : (3:ℝ)^d*factor d M = M := by rw [factor,mul_div_cancel₀ _ (by positivity)]
  have hq := (pow_pos hp b).ne'
  apply le_of_eq
  conv_lhs => rw [← h]
  field_simp

theorem floor_le (d i : ℕ) : d*(i/d) ≤ i := Nat.mul_div_le i d

def score (i x : ℕ) : ℝ := topLog (density t (i/d) x)

def price (d M L : ℕ) (hd : 0 < d) (hM : 0 < M) : Price (Book d M L) where
  score := score
  allowed := fun i => d ∣ i
  C := d*log 3
  pos := mul_pos (by positivity) (log_pos (by norm_num))
  base := by simp [score,topLog]
  congr := by
    intro t n x z h
    rw [score,score,density_congr t (h.of_dvd (Nat.pow_dvd_pow _ (floor_le d n)))]
  step := by
    intro t n x
    have hlog := log_pos (by norm_num : (1:ℝ)<3)
    have h : (n+1)/d = n/d ∨ (n+1)/d = n/d+1 := by
      have hl := Nat.div_le_div_right (show n ≤ n+1 by omega) (c:=d)
      have hu := Nat.div_le_div_right (show n+1 ≤ n+d by omega) (c:=d)
      rw [Nat.add_div_right _ hd] at hu
      omega
    unfold score
    rcases h with e|e
    · rw [e]
      exact le_add_of_nonneg_right (by positivity)
    rw [e]
    have h₁ : density t (n/d+1) x ≤ density t (n/d) x * exp (d*log 3) := by
      rw [exp_nat_mul,exp_log (by norm_num : (0:ℝ)<3)]
      exact density_step t hM _ _
    exact sub_le_iff_le_add'.mp ((le_max_right _ _).trans (topLog_gain (by positivity) h₁))

theorem aligned_score (hd : 0 < d) (hM : 0 < M) (b x : ℕ) :
    (price d M L hd hM).score t (d*b) x = topLog (density t b x) := by
  change topLog (density t (d*b/d) x) = _
  rw [Nat.mul_div_cancel_left _ hd]

end Book
end
end Extreme
