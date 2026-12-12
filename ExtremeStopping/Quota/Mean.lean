import ExtremeStopping.Quota.Cheap

/-!
# Prefix bound for the minimum mean clock
Take an optimal lot at the low target, then attach an optimal lot at the
residual target of each low word. Its exact cardinality may exceed the
combined quota. The minimization inequality handles the excess directly.
-/

namespace Extreme
open Finset CollatzEntropyBlock
noncomputable section

theorem meanPrice_add {C B : ℕ} (hC : 11 ≤ C) (hB : 0 < B) (l x : ℕ)
    {n : ℕ} (y : Block n) :
    (quota B l : ℝ) * (meanPrice C B (l+n) (x+3^l*y.val) - meanPrice C B l x) ≤
      ∑ w ∈ bestLot C B l x, meanPrice C B n (residual x w y).val := by
  let A := bestLot C B l x
  let T := fun w => bestLot C B n (residual x w y).val
  have ha : ∀ w ∈ A, w.length = l := fun _ hw => (bestLot_cheap hC hB hw).1
  have hcard : (stack A T).card = quota B l * quota B n := by
    rw [card_stack ha]
    simp only [T, bestLot_card hC hB, sum_const, smul_eq_mul, A]
  have hcheap : ∀ z ∈ stack A T, Cheap C (l+n) (x+3^l*y.val) z := by
    intro z hz
    obtain ⟨w,hw,v,hv,rfl⟩ := mem_stack.mp hz
    obtain ⟨hl,hc,hx⟩ := bestLot_cheap hC hB hw
    obtain ⟨hn,hd,hy⟩ := bestLot_cheap hC hB hv
    refine ⟨?_,?_,?_⟩
    · rw [List.length_append, hl, hn]
    · rw [clk_append, Nat.mul_add]
      exact Nat.add_le_add hc hd
    · rw [← hl, legal_append hn]
      exact ⟨hx,hy⟩
  have hsum : (∑ z ∈ stack A T, (clk z : ℝ)) =
      (quota B n : ℝ) * ((quota B l : ℝ) * meanPrice C B l x +
        ∑ w ∈ A, meanPrice C B n (residual x w y).val) := by
    rw [sum_stack ha, quota_mul_meanPrice, ← sum_add_distrib, mul_sum]
    refine sum_congr rfl ?_
    intro w _
    simp only [T,clk_append,Nat.cast_add,sum_add_distrib,sum_const,nsmul_eq_mul,
      bestLot_card hC hB,mul_add,quota_mul_meanPrice]
  have hbest := meanPrice_best hC hB hcheap (by rw [hcard]; exact quota_add hB l n)
  rw [hcard,Nat.cast_mul,hsum] at hbest
  rw [mul_sub,sub_le_iff_le_add,add_comm _ ((quota B l : ℝ) * meanPrice C B l x)]
  apply (mul_le_mul_iff_right₀ (quota_pos_real B n)).mp
  rw [← mul_assoc,mul_comm (quota B n : ℝ)]
  exact hbest

/-- Appending one trit to a fixed target increases the minimum mean
clock by at most the per-letter cap. -/
theorem meanPrice_step {C B : ℕ} (hC : 11 ≤ C) (hB : 0 < B) (i x : ℕ) :
    meanPrice C B (i+1) x ≤ meanPrice C B i x + C := by
  have h := meanPrice_add hC hB i x (0 : Block 1)
  simp only [ZMod.val_zero,mul_zero,add_zero] at h
  rw [add_comm (meanPrice C B i x) (C : ℝ), ← sub_le_iff_le_add]
  apply (mul_le_mul_iff_right₀ (quota_pos_real B i)).mp
  refine h.trans ?_
  calc
    _ ≤ ∑ _w ∈ bestLot C B i x, (C : ℝ) := by
      apply sum_le_sum
      intro w _
      simpa using meanPrice_le hC hB 1 (residual x w (0 : Block 1)).val
    _ = _ := by rw [sum_const,nsmul_eq_mul,bestLot_card hC hB]

end
end Extreme
