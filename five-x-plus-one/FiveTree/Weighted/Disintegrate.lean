import FiveTree.Weighted.Words
import FiveTree.Inverse.Join

/-!
# Weighted disintegration over the next digits

At the critical slope the average on a uniform next block cannot
increase. No cutoff depends on the next block, or on a chosen target.
-/

namespace Five.Tilt
open FiveEntropy Real Finset
open scoped Classical
noncomputable section

def pool (k n x : ℕ) : Lot := meet (words k n) x

theorem pool_length {k n x : ℕ} {w : Word} (hw : w ∈ pool k n x) : w.length = n :=
  length (mem_meet.mp hw).1

def μ (k n x : ℕ) : ℝ := ∑ w ∈ pool k n x, weight τ w

theorem nn (k n x : ℕ) : 0 ≤ μ k n x := sum_nonneg fun w _ => (wt_pos w).le

@[simp] theorem zero (k x : ℕ) : μ k 0 x = 1 := by
  have he : pool k 0 x = {[]} := by
    ext w
    rw [pool,mem_meet,words,mem_singleton]
    exact and_iff_left_of_imp (by rintro rfl; simp [Legal,Link,Nat.ModEq])
  simp [μ,he,weight]

theorem congruent (k n : ℕ) {x z : ℕ} (h : x ≡ z [MOD 5^n]) :
    μ k n x = μ k n z := by
  rw [μ,μ,pool,pool,meet_congr (fun _ hw => length hw) h]

theorem crude (k n x : ℕ) : μ k n x ≤ 5^n :=
  (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun w _ _ => (wt_pos w).le)).trans
    (full_mass k n)

theorem disintegrate (k l n x : ℕ) (y : Block n) :
    μ k (l+n) (x + 5^l*y.val) =
      ∑ w ∈ pool k l x, weight τ w * μ k n (residual x w y).val := by
  have hp : ∀ w ∈ words k l, w.length = l := fun _ hw => length hw
  have hq : ∀ w ∈ words k n, w.length = n := fun _ hw => length hw
  rw [μ,pool,split,meet_pack hp hq,
    sum_stack (fun w hw => hp w (mem_meet.mp hw).1)]
  simp only [μ,pool,weight,clk_append,pow_add,mul_sum]

theorem uniform_mass (k n : ℕ) :
    (∑ x : Block n, μ k n x.val) ≤ (Fintype.card (Block n) : ℝ) := by
  let f (w : Word) := (out w 0 0 : Block n)
  have h (x : Block n) : pool k n x.val = (words k n).filter (fun w => f w = x) := by
    apply filter_congr
    intro w hw
    unfold Legal
    rw [← out_eq_mod w 0 0 x.val]
    rw [length hw,Nat.add_zero,← ZMod.natCast_eq_natCast_iff,ZMod.natCast_zmod_val]
  simp only [μ,h,sum_filter]
  rw [sum_comm]
  simpa only [sum_ite_eq,mem_univ,if_true,ZMod.card,Nat.cast_pow,Nat.cast_ofNat]
    using (full_mass k n)

theorem next_mass (k l n x : ℕ) :
    (∑ y : Block n, μ k (l+n) (x+5^l*y.val)) ≤
      (Fintype.card (Block n):ℝ) * μ k l x := by
  simp_rw [disintegrate]
  rw [sum_comm,μ,mul_sum]
  apply sum_le_sum
  intro w _
  rw [←mul_sum,mul_comm _ (weight τ w)]
  exact mul_le_mul_of_nonneg_left
    ((Equiv.sum_comp (residualEquiv x w) (fun y : Block n => μ k n y.val)).le.trans
      (uniform_mass k n)) (wt_pos _).le

theorem cap (k l n x : ℕ) (y : Block n) {A : ℝ} (h : ∀ z, μ k n z ≤ A) :
    μ k (l+n) (x+5^l*y.val) ≤ μ k l x * A := by
  rw [disintegrate,μ,sum_mul]
  exact sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (h _) (wt_pos _).le

theorem step (k l x : ℕ) : μ k (l+1) x ≤ μ k l x * 5 := by
  simpa using cap k l 1 x 0 (crude k 1)

end
end Five.Tilt
