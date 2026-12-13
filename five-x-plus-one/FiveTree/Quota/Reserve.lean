import Mathlib.Analysis.SpecialFunctions.Log.Basic
import FiveTree.Quota.Mean

/-!
# From low mean clocks to a uniform exponential reserve
At any nonzero length, trimming at v*n retains a fraction at least
(v-u)/v of a lot of mean at most u*n. Only a fixed factor is lost.
-/

namespace Five
open Real Filter Finset
open scoped Classical

/-- A finite estimate, with the fraction independent of the target and length. -/
theorem retained_of_mean {C B n x : ℕ} (hC : 77 ≤ C) (hB : 0 < B) (hn : 0 < n)
    {u v : ℝ} (hu : 0 < u) (hv : u < v) (h : meanPrice C B n x ≤ u*n) :
    ∃ F : Lot, (quota B n : ℝ) * ((v-u)/v) ≤ (F.card : ℝ) ∧
      ∀ w ∈ F, w.length = n ∧ (clk w : ℝ) ≤ v*n ∧ Legal w x := by
  let A := bestLot C B n x
  let P := fun w : Word => (clk w : ℝ) ≤ v*n
  let F := A.filter P
  have hs : (∑ _w ∈ A, v*(n : ℝ)) ≤
      ∑ w ∈ A, ((if P w then v*n else 0) + (clk w : ℝ)) := by
    apply sum_le_sum
    intro w _
    by_cases hw : P w
    · rw [if_pos hw]
      exact le_add_of_nonneg_right (Nat.cast_nonneg _)
    · rw [if_neg hw,zero_add]
      exact le_of_not_ge hw
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul] at hs
  change (A.card : ℝ)*(v*n) ≤ (F.card : ℝ)*(v*n) + ∑ w ∈ A, (clk w : ℝ) at hs
  rw [show A.card = quota B n from bestLot_card hC hB n x, ← quota_mul_meanPrice] at hs
  refine ⟨F, ?_, ?_⟩
  · rw [← mul_div_assoc, div_le_iff₀ (hu.trans hv)]
    apply (mul_le_mul_iff_left₀ (show (0:ℝ)<n by exact_mod_cast hn)).mp
    linarith only [hs, mul_le_mul_of_nonneg_left h (quota_pos_real B n).le]
  · intro w hw
    obtain ⟨ha,hp⟩ := mem_filter.mp hw
    obtain ⟨hl,_,hx⟩ := bestLot_cheap hC hB ha
    exact ⟨hl,hp,hx⟩

theorem eventually_linear_exp {c K : ℝ} (hc : 0 < c) (hK : 0 < K) :
    ∀ᶠ m : ℕ in atTop, K*(m : ℝ) < exp (c*m) := by
  have hp : 0 < c/2 := by positivity
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const hp
  filter_upwards [eventually_gt_atTop 0,
    ht.eventually (eventually_ge_atTop (log K - log (c/2)))] with m hm hh
  change log K - log (c/2) ≤ m * (c/2) at hh
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hl := log_le_sub_one_of_pos (mul_pos hp hm')
  rw [log_mul hp.ne' hm'.ne'] at hl
  apply (log_lt_log_iff (by positivity) (exp_pos _)).mp
  rw [log_mul hK.ne' hm'.ne',log_exp]
  linarith only [hh,hl]

end Five
