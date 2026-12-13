import FiveTree.Weighted.Disintegrate
import FiveTree.Tables.Density

/-!
# Conditional saving for the logarithm of the tilted mass

We average clipped gains under uniform extensions only. This costs
at most one in total rather than one per digit.
-/

namespace Five.Tilt
open FiveEntropy Real Finset Filter
open scoped Classical
noncomputable section

def price : Price ℕ where
  score k i x := topLog (μ k i x)
  allowed _ := True
  C := log 5
  pos := log_pos (by norm_num)
  base := by simp [topLog]
  congr := fun k n _ _ h => congrArg _ (congruent k n h)
  step := by
    intro k n x
    have hlog := log_pos (by norm_num : (1:ℝ)<5)
    have h : μ k (n+1) x ≤ μ k n x * exp (log 5) := by
      rw [exp_log (by norm_num : (0:ℝ)<5)]
      exact step _ _ _
    exact sub_le_iff_le_add'.mp ((le_max_right _ _).trans (topLog_gain hlog.le h))

theorem gain_eq (k l n x : ℕ) (y : Block n) :
    price.gain n k l x y = max 0 (topLog (μ k (l+n) (x%5^l+5^l*y.val)) -
      topLog (μ k l (x%5^l))) := by
  rw [congruent k l (Nat.mod_modEq _ _)]
  rfl

theorem gain_average (k l n x : ℕ) :
    (∑ y, price.gain n k l x y) ≤ Fintype.card (Block n) := by
  simp_rw [gain_eq]
  calc
    _ ≤ ∑ y : Block n, μ k (l+n) (x%5^l+5^l*y.val) / max 1 (μ k l (x%5^l)) :=
      sum_le_sum (fun y _ => topLog_mean (nn k _ _))
    _ ≤ _ := by
      simp only [div_eq_mul_inv,←sum_mul]
      rw [← div_eq_mul_inv,div_le_iff₀ (by positivity)]
      exact (next_mass k l n _).trans (mul_le_mul_of_nonneg_left (le_max_right _ _)
        (by positivity))

theorem saving {a : ℝ} (ha : 0 < a) (env : price.Envelope a) : price.Saving a := by
  refine ⟨a/2,by positivity,?_⟩
  intro e he
  obtain ⟨N,hN⟩ := env.1 e he
  obtain ⟨j,hj⟩ := exists_nat_gt (1/(a/2))
  let n := j+N+1
  have hn : N ≤ n := by unfold n; omega
  have hu : 1 ≤ (a-a/2)*n := by
    rw [show a-a/2=a/2 by ring,mul_comm]
    exact (div_le_iff₀ (by positivity)).mp
      (hj.le.trans (by exact_mod_cast (show j ≤ n by unfold n; omega)))
  refine ⟨n,by unfold n; omega,?_⟩
  intro k l x
  constructor
  · intro y
    rw [gain_eq]
    exact topLog_gain (by positivity) (cap k l n _ y
      (fun z => topLog_to_exp (hN n hn trivial k z)))
  · exact (gain_average k l n x).trans (le_mul_of_one_le_right (by positivity) hu)

end
end Five.Tilt
