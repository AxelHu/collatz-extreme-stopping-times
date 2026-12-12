import ExtremeStopping.Tables.Saving
import ExtremeStopping.Transport.Cut

/-!
# A pointwise subfamily of well-performing residuals

Near an extremal positive *log density*, retain the shifts whose residual
density is within O(r n) of extremal. This can cost an exponentially small
fraction exp(-5r n), not a constant fraction. It is its logarithm which is
controlled in the subsequent entropy comparison.
-/

namespace Extreme
open CollatzEntropyBlock Real Finset Filter
open scoped Classical
noncomputable section

theorem retained {ι : Type} (W : Finset ι) (f : ι → ℝ) {A r : ℝ}
    (hr : log 2 ≤ r) (big : (W.card:ℝ) * exp (A-3*r) ≤ ∑ w ∈ W, f w)
    (cap : ∀ w ∈ W, f w ≤ exp (A+r)) :
    ∃ T ⊆ W, (W.card:ℝ) * exp (-5*r) ≤ T.card ∧
      ∀ w ∈ T, exp (A-4*r) ≤ f w := by
  let T := W.filter (fun w => exp (A-4*r) ≤ f w)
  refine ⟨T,filter_subset _ _,?_,fun _ h => (mem_filter.mp h).2⟩
  have h : (∑ w ∈ W, f w) ≤ ↑W.card * exp (A-4*r) + ↑T.card * exp (A+r) := by
    have upper (w : ι) (hw : w ∈ W) :
        f w ≤ exp (A-4*r) + if exp (A-4*r) ≤ f w then exp (A+r) else 0 := by
      split
      · exact (cap w hw).trans (le_add_of_nonneg_left (exp_pos _).le)
      · next he => simpa using (le_of_not_ge he)
    refine (sum_le_sum upper).trans_eq ?_
    rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  have h2 : 2*exp (A-4*r) ≤ exp (A-3*r) := by
    calc
      _ ≤ exp r * exp (A-4*r) := mul_le_mul_of_nonneg_right
        ((log_le_iff_le_exp (by norm_num : (0:ℝ) < 2)).mp hr) (exp_pos _).le
      _ = _ := by rw [←exp_add]; ring_nf
  apply (mul_le_mul_iff_left₀ (exp_pos (A+r))).mp
  rw [mul_assoc,←exp_add,show -5*r+(A+r) = A-4*r by ring]
  linarith only [h,big,mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α:=ℝ) W.card)]

namespace Book
variable {d M L : ℕ} (t : Book d M L)

theorem factor_one (h : 3^d ≤ M) : 1 ≤ factor d M := by
  rw [factor,le_div_iff₀ (by positivity),one_mul]
  exact_mod_cast h

theorem positive_prefix (hM : 0 < M) (b m x : ℕ) (y : Block (d*m))
    {a r l n : ℝ} (hrs : 0 ≤ r) (hln : l ≤ n)
    (h : exp ((a-r)*(l+n)) ≤ density t (b+m) (x+3^(d*b)*y.val))
    (hmax : ∀ z, topLog (density (tail t b) m z) ≤ (a+r)*n) :
    exp (a*l - 3*r*n) ≤ density t b x := by
  apply (mul_le_mul_iff_left₀ (exp_pos ((a+r)*n))).mp
  rw [←exp_add]
  refine (exp_le_exp.mpr ?_).trans (h.trans (density_cap t hM b m x y
    (fun z => topLog_to_exp (hmax z))))
  linarith only [mul_le_mul_of_nonneg_left hln hrs]

theorem positive_mean (hM : 0 < M) (b m x : ℕ) (y : Block (d*m))
    {a r l n : ℝ} (hrs : 0 ≤ r) (hln : l ≤ n)
    (h : exp ((a-r)*(l+n)) ≤ density t (b+m) (x+3^(d*b)*y.val))
    (hmax : topLog (density t b x) ≤ (a+r)*l) :
    ((legalLot t b x).card:ℝ)*exp (a*n-3*(r*n)) ≤
      ∑ w ∈ legalLot t b x, density (tail t b) m (residual x w y).val := by
  have he : ((legalLot t b x).card:ℝ) = density t b x * factor d M ^ b :=
    (div_mul_cancel₀ _ (pow_pos (factor_pos d hM) b).ne').symm
  rw [← density_add t hM,he,mul_right_comm]
  refine mul_le_mul_of_nonneg_right ?_ (pow_pos (factor_pos d hM) b).le
  refine ((mul_le_mul_of_nonneg_right (topLog_to_exp hmax) (exp_pos _).le).trans ?_)
  rw [←exp_add]
  refine (exp_le_exp.mpr ?_).trans h
  linarith only [mul_le_mul_of_nonneg_left hln hrs]

end Book
end
end Extreme
