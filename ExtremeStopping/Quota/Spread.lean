import ExtremeStopping.Quota.Average

/-!
# Large residual slices for the trimmed mean

An almost maximal full price forces at least half of its prefix menu to
yield large residual prices. One of the possible prefix clocks then
retains all but a polynomial factor of the menu's size.
-/
namespace Extreme
open CollatzEntropyBlock Real Finset Filter
open scoped Classical
noncomputable section

theorem spread_high (W : Lot) (f : Word → ℝ) {t v : ℝ} (hv : 0 < v)
    (h : W.card * (t-3*v) ≤ ∑ w ∈ W, f w)
    (cap : ∀ w ∈ W, f w ≤ t+v) :
    ∃ A : Lot, A ⊆ W ∧ (W.card:ℝ) ≤ 2*A.card ∧ ∀ w ∈ A, t-7*v ≤ f w := by
  let P := fun w => t-7*v ≤ f w
  let A := W.filter P
  refine ⟨A,filter_subset _ _,?_,fun _ hw => (mem_filter.mp hw).2⟩
  have hs : (∑ w ∈ W, f w) ≤ ∑ w ∈ W, ((t-7*v) + if P w then 8*v else 0) := by
    apply sum_le_sum
    intro w hw
    split
    · linarith only [cap w hw]
    · rename_i hn
      exact (le_of_not_ge hn).trans (by simp)
  rw [sum_add_distrib,←sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at hs
  change _ ≤ _ + (A.card:ℝ)*(8*v) at hs
  apply (mul_le_mul_iff_left₀ hv).mp
  linarith only [h,hs]

theorem spread_clock (A : Lot) {b : ℕ} (hc : ∀ w ∈ A, clk w ≤ b) :
    ∃ c : Fin (b+1), ∃ U : Lot, U ⊆ A ∧
      (A.card:ℝ) ≤ ((b:ℝ)+1)*U.card ∧ ∀ w ∈ U, clk w = c.val := by
  let F := fun i => A.filter fun w => clk w = i
  have hn : (range (b+1)).Nonempty := ⟨0,mem_range.mpr (by omega)⟩
  obtain ⟨i,hi,hm⟩ := exists_max_image (range (b+1)) (fun j => (F j).card) hn
  refine ⟨⟨i,mem_range.mp hi⟩,F i,filter_subset _ _,?_,fun _ hw => (mem_filter.mp hw).2⟩
  have maps : (A : Set Word).MapsTo clk (range (b+1)) := by
    intro w hw
    exact mem_range.mpr (Nat.lt_succ_of_le (hc w hw))
  have eq : A.card = ∑ j ∈ range (b+1), (F j).card := card_eq_sum_card_fiberwise maps
  have h : A.card ≤ (b+1)*(F i).card := by
    rw [eq]
    exact (sum_le_sum hm).trans (by rw [sum_const,card_range,smul_eq_mul])
  exact_mod_cast h
theorem trimmed_spread {C B l n : ℕ} (hC : 11 ≤ C) (hB : 0 < B)
    (x : ℕ) (y : Block n) {a r : ℝ} (hr : 0 < r) (hn : (0:ℝ)<n) (hl : (l:ℝ) ≤ n)
    (high : (a-r)*((l:ℝ)+n) ≤ meanPrice C B (l+n) (x+3^l*y.val))
    (low : meanPrice C B l x ≤ (a+r)*l)
    (cap : ∀ z, meanPrice C B n z ≤ (a+r)*n) :
    a*l-3*r*n ≤ meanPrice C B l x ∧
      ∃ c : Fin (C*l+1), ∃ U : Lot, U ⊆ bestLot C B l x ∧
        ((bestLot C B l x).card:ℝ) ≤ 2*((↑(C*l):ℝ)+1)*U.card ∧
        ∀ w ∈ U, clk w = c.val ∧ a*n-7*(r*n) ≤ meanPrice C B n (residual x w y).val := by
  let W := bestLot C B l x
  let f := fun w => meanPrice C B n (residual x w y).val
  have eq : W.card = quota B l := bestLot_card hC hB l x
  have hq : (0:ℝ)<W.card := by rw [eq]; exact quota_pos_real B l
  have H : (W.card:ℝ) * (meanPrice C B (l+n) (x+3^l*y.val) - meanPrice C B l x) ≤
      ∑ w ∈ W, f w := by rw [eq]; exact meanPrice_add hC hB l x y
  have hln := mul_le_mul_of_nonneg_left hl hr.le
  constructor
  · have c : (∑ w ∈ W, f w) ≤ (W.card:ℝ)*((a+r)*n) := by
      refine (sum_le_sum (s:=W) (fun w _ => (show f w ≤ (a+r)*n from cap _))).trans ?_
      rw [sum_const,nsmul_eq_mul]
    have m := (mul_le_mul_iff_right₀ hq).mp (H.trans c)
    linarith only [m,high,hln]
  · have h : (W.card:ℝ) * (a*n-3*(r*n)) ≤ ∑ w ∈ W, f w := by
      refine (mul_le_mul_of_nonneg_left ?_ hq.le).trans H
      linarith only [hln,high,low]
    obtain ⟨A,hA,hW,hf⟩ := spread_high W f (mul_pos hr hn) h
      (fun w _ => by rw [←add_mul]; exact cap _)
    obtain ⟨c,U,hU,hc,hh⟩ := spread_clock (b:=C*l) A
      (fun w hw => (bestLot_cheap hC hB (hA hw)).2.1)
    refine ⟨c,U,hU.trans hA,?_,fun w hw => ⟨hh w hw,hf w (hU hw)⟩⟩
    change (W.card:ℝ) ≤ _
    linarith only [hc,hW]

end
end Extreme
