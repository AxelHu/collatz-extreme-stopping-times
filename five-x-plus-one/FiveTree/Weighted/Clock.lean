import FiveTree.Weighted.Disintegrate
import FiveTree.Tables.Retain

/-!
# Concentration at a single moderate prefix clock

Choose a prefix clock by its contribution, not by its population.
Inside that fibre the weights are equal. Outside the moderate range
the unconditional tail estimate applies.
-/

namespace Five.Tilt
open FiveEntropy Real Finset
open scoped Classical
noncomputable section

def short (k l x : ℕ) : Lot := (pool k l x).filter fun w => clk w ≤ 64*l
def part (k l x i : ℕ) : Lot := (short k l x).filter fun w => clk w = i

theorem sub {k l x i : ℕ} : part k l x i ⊆ pool k l x :=
  (filter_subset _ _).trans (filter_subset _ _)

theorem known {k l x i : ℕ} {w : Word} (hw : w ∈ part k l x i) :
    w.length = l ∧ clk w = i ∧ Legal w x :=
  ⟨pool_length (sub hw),(mem_filter.mp hw).2,(mem_meet.mp (sub hw)).2⟩

theorem choose_part {k l x : ℕ} (f : Word → ℝ) {D : ℝ} (hD : 0 ≤ D)
    (hcap : ∀ w, f w ≤ D) :
    ∃ c : Fin (64*l+1),
      (∑ w ∈ pool k l x, weight τ w*f w) ≤
        ((↑(64*l):ℝ)+1) * (τ^c.val * ∑ w ∈ part k l x c.val, f w) + D := by
  let g := fun w => weight τ w*f w
  let T := (pool k l x).filter fun w => ¬ clk w ≤ 64*l
  have ht : (∑ w ∈ T, g w) ≤ D := by
    have h₁ : T ⊆ words k l := fun w hw => (mem_meet.mp (mem_filter.mp hw).1).1
    have h₂ : ∀ w ∈ T, 64*l ≤ clk w := fun w hw => le_of_not_ge (mem_filter.mp hw).2
    calc
      _ ≤ ∑ w ∈ T, weight τ w*D :=
        sum_le_sum (fun w _ => mul_le_mul_of_nonneg_left (hcap _) (wt_pos w).le)
      _ ≤ D := by rw [←sum_mul]; exact mul_le_of_le_one_left hD (long_mass h₁ h₂)
  have maps : ∀ w ∈ short k l x, clk w ∈ range (64*l+1) :=
    fun w hw => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hw).2)
  have hn : (range (64*l+1)).Nonempty := ⟨0,mem_range.mpr (by omega)⟩
  obtain ⟨i,hi,hm⟩ := exists_max_image (range (64*l+1))
    (fun j => ∑ w ∈ part k l x j, g w) hn
  have he : (∑ w ∈ part k l x i, g w) = τ^i * ∑ w ∈ part k l x i, f w := by
    rw [mul_sum]
    exact sum_congr rfl fun w hw => by dsimp only [g,weight]; rw [(known hw).2.1]
  have hsum : (∑ w ∈ short k l x, g w) ≤
      ((↑(64*l):ℝ)+1) * (τ^i * ∑ w ∈ part k l x i, f w) := by
    rw [←sum_fiberwise_of_maps_to maps g,←he]
    exact (sum_le_sum hm).trans (by rw [sum_const,card_range,nsmul_eq_mul,
      Nat.cast_add,Nat.cast_one])
  refine ⟨⟨i,mem_range.mp hi⟩,?_⟩
  exact (sum_filter_add_sum_filter_not (pool k l x) (fun w => clk w ≤ 64*l) g).symm.le.trans
    (add_le_add hsum ht)

theorem heavy_part {k l x : ℕ} (f : Word → ℝ) {P Q r : ℝ} (hr : 0 < r)
    (hp : 20*r ≤ P) (hpoly : 2*((↑(64*l):ℝ)+1) ≤ exp r)
    (hcap : ∀ w, f w ≤ exp (Q+r))
    (hwhole : exp (P+Q-2*r) ≤ ∑ w ∈ pool k l x, weight τ w*f w) :
    ∃ c : Fin (64*l+1), exp (P+Q-3*r) ≤ τ^c.val * ∑ w ∈ part k l x c.val, f w := by
  obtain ⟨c,hc⟩ := choose_part (k:=k) (l:=l) (x:=x) f (exp_pos _).le hcap
  refine ⟨c,?_⟩
  have h2 : 2 ≤ exp r := by linarith only [hpoly,Nat.cast_nonneg (α:=ℝ) (64*l)]
  have htail : 2*exp (Q+r) ≤ exp (P+Q-2*r) := by
    refine (mul_le_mul_of_nonneg_right h2 (exp_pos _).le).trans ?_
    rw [←exp_add,exp_le_exp]
    linarith only [hp,hr]
  have h := mul_le_mul_of_nonneg_right hpoly (exp_pos (P+Q-3*r)).le
  rw [←exp_add,show r+(P+Q-3*r)=P+Q-2*r by ring] at h
  apply (mul_le_mul_iff_right₀ (by positivity : (0:ℝ)<(↑(64*l):ℝ)+1)).mp
  linarith only [h,htail,hwhole,hc]

theorem concentrated {k l x : ℕ} (f : Word → ℝ) {P Q r : ℝ} (hr : 0 < r)
    (hp : 20*r ≤ P) (hpoly : 2*((↑(64*l):ℝ)+1) ≤ exp r)
    (hcap : ∀ w, f w ≤ exp (Q+r)) (hlow : μ k l x ≤ exp (P+r))
    (hwhole : exp (P+Q-2*r) ≤ ∑ w ∈ pool k l x, weight τ w*f w) :
    ∃ c : Fin (64*l+1), ∃ T ⊆ part k l x c.val, exp (P-14*r) ≤ T.card ∧
      ((part k l x c.val).card:ℝ) * exp (-10*r) ≤ T.card ∧
      ∀ w ∈ T, exp (Q-8*r) ≤ f w := by
  obtain ⟨c,hc⟩ := heavy_part f hr hp hpoly hcap hwhole
  let W := part k l x c.val
  have hweight : τ^c.val * (W.card:ℝ) ≤ exp (P+r) := by
    calc
      _ = ∑ w ∈ W, τ^c.val := by rw [sum_const,nsmul_eq_mul,mul_comm]
      _ = ∑ w ∈ W, weight τ w :=
        sum_congr rfl fun w hw => by rw [weight,(known hw).2.1]
      _ ≤ μ k l x := sum_le_sum_of_subset_of_nonneg sub (fun w _ _ => (wt_pos _).le)
      _ ≤ _ := hlow
  have hsize : exp (P-4*r) ≤ W.card := by
    apply (mul_le_mul_iff_left₀ (exp_pos (Q+r))).mp
    rw [←exp_add,show P-4*r+(Q+r)=P+Q-3*r by ring]
    refine hc.trans ?_
    rw [mul_sum,←nsmul_eq_mul,←sum_const]
    exact sum_le_sum fun w hw => by
      have hw' : τ^c.val ≤ 1 := pow_le_one₀ pos.le (by norm_num [τ])
      exact (mul_le_mul_of_nonneg_left (hcap _) (pow_pos pos _).le).trans
        (mul_le_of_le_one_left (exp_pos _).le hw')
  have hmean : (W.card:ℝ)*exp (Q-3*(2*r)) ≤ ∑ w ∈ W, f w := by
    apply (mul_le_mul_iff_right₀ (pow_pos pos c.val)).mp
    rw [←mul_assoc]
    refine (mul_le_mul_of_nonneg_right hweight (exp_pos _).le).trans ?_
    rw [←exp_add]
    exact (exp_le_exp.mpr (by linarith only [hr])).trans hc
  have hr2 : log 2 ≤ 2*r := by
    apply le_trans _ (show r ≤ 2*r by linarith only [hr])
    exact (log_le_iff_le_exp (by norm_num : (0:ℝ)<2)).mpr
      (by linarith only [hpoly,Nat.cast_nonneg (α:=ℝ) (64*l)])
  obtain ⟨T,hT,ht,hf⟩ := retained W f hr2 hmean
    (fun w _ => (hcap w).trans (exp_le_exp.mpr (by linarith only [hr])))
  rw [show -5*(2*r)=-10*r by ring] at ht
  refine ⟨c,T,hT,?_,ht,fun w hw => ?_⟩
  · refine le_trans ?_ ((mul_le_mul_of_nonneg_right hsize (exp_pos _).le).trans ht)
    rw [←exp_add,show P-4*r+ -10*r=P-14*r by ring]
  · rw [show Q-8*r=Q-4*(2*r) by ring]
    exact hf w hw

end
end Five.Tilt
