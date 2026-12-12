import ExtremeStopping.Transport.Grid
import ExtremeStopping.Entropy.Fibres

/-!
# Extremal squeeze

All entropy scores are taken on laws supported on near-extreme sets.
Conditioning additionally on a short clock label costs at most its
log-cardinality. Neither posterior relative entropy nor passage of
expectations through a limiting sequence is needed.
-/

namespace Extreme
open CollatzEntropyBlock Real Finset Filter
open scoped Classical
noncomputable section

theorem supported_push {Ω α : Type} [Fintype Ω] {μ : Ω → ℝ} {f : Ω → α}
    {x : α} (h : 0 < push μ f x) : ∃ w, 0 < μ w ∧ f w = x := by
  by_contra! hh
  exact (not_le.mpr h) (sum_nonpos fun w _ => by
    split
    · next e => exact le_of_not_gt (fun hp => hh w hp e)
    · exact le_rfl)

theorem split_val {l n : ℕ} (w : Block (l+n)) :
    (w.val : Block l).val + 3^l*(window n l w).val = w.val := by
  rw [window,ZMod.val_natCast,ZMod.val_natCast,←Nat.mod_mul,←pow_add,Nat.mod_eq_of_lt w.val_lt]

private theorem extra_label {Ω α : Type} [Fintype Ω] [Fintype α] {μ : Ω → ℝ} (hμ : Prob μ)
    (x : Ω → α) {b : ℕ} (c : Ω → Fin (b+1)) :
    entropy (push μ fun w => (x w,c w)) ≤ entropy (push μ x) + log (b+1:ℝ) := by
  have h := cond_bound hμ c x
  rw [Fintype.card_fin,Nat.cast_add,Nat.cast_one,CollatzEntropyBlock.cond] at h
  have e : entropy (push μ fun w => (x w,c w)) = entropy (push μ fun w => (c w,x w)) := by
    apply entropy_fibers
    intros
    simp only [Prod.mk.injEq,and_comm]
  linarith only [h,e]

namespace Price
variable {τ : Type} (P : Price τ)

/-- The one terminal obstruction both price arguments will use. -/
theorem squeeze {a : ℝ} (ha : 0 < a) (env : P.Envelope a)
    (save : P.Saving a) (grow : P.Expansion a) : False := by
  obtain ⟨R,_,_,hi,lo⟩ := P.near_rate env
  obtain ⟨k,hk,make⟩ := grow
  obtain ⟨δ,hδ,L,det⟩ := P.detect ha save hk
  let ε := δ/8
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨e,he,N,bound⟩ := hi ε hε
  let u := min e ε
  have hu : 0 < u := lt_min he hε
  have hue : u ≤ e := min_le_left _ _
  have huε : u ≤ ε := min_le_right _ _
  obtain ⟨ξ,hξ,M,split⟩ := make u hu (max L N)
  obtain ⟨m,hm,μ,⟨hμ,hv,t,hT⟩,hmin⟩ := lo ε hε ξ hξ M
  obtain ⟨l,n,rfl,hl,hn,⟨A⟩⟩ := split m hm hv t
  let Ω := Block (l+n)
  let x : Ω → Block l := fun w => (w.val : Block l)
  let y : Ω → Block n := window n l
  have hS (w : Ω) (hw : 0 < μ w) := A.shifts (x w) (y w) (by
    have ht := hT w hw
    rw [Nat.cast_add] at ht
    dsimp only [x,y]
    rw [split_val]
    exact ht)
  have hle (j : ℕ) : (a-e)*j ≤ (a-u)*(j:ℝ) :=
    mul_le_mul_of_nonneg_right (sub_le_sub_left hue a) (Nat.cast_nonneg _)
  have hLow : P.Near a e l (push μ x) := by
    refine ⟨hμ.push x,A.low,A.p,?_⟩
    intro z hz
    obtain ⟨w,hw,rfl⟩ := supported_push hz
    exact (hle l).trans (hS w hw).1
  have sel : ∀ w : Ω, ∃ c : Fin (A.b+1), ∃ K : Finset (Block n), 0 < μ w →
      K.Nonempty ∧ K ⊆ A.J (x w,c) ∧ k*n ≤ log K.card ∧
      log (A.J (x w,c)).card ≤ log K.card + u*n ∧
      ∀ z ∈ K, (a-u)*n ≤ P.score A.q n (z+A.v c (y w)).val := by
    intro w
    by_cases hw : 0 < μ w
    · obtain ⟨c,K,h⟩ := (hS w hw).2
      exact ⟨c,K,fun _ => h⟩
    · exact ⟨0,∅,fun h => (hw h).elim⟩
  choose c K hK using sel
  let X := fun w : Ω => (x w,c w)
  let V := fun w : Ω => A.v (c w) (y w)
  have dec : ∀ i j, 0 < μ i → 0 < μ j → X i=X j → V i=V j → i=j := by
    intro i j _ _ he hvv
    obtain ⟨hx,hc⟩ := Prod.mk.inj he
    dsimp only [V] at hvv
    rw [hc] at hvv
    have hy := A.inj _ hvv
    apply ZMod.val_injective
    have hi' : (x i).val + 3^l * (y i).val = i.val := split_val _
    have hj' : (x j).val + 3^l * (y j).val = j.val := split_val _
    rw [←hi',←hj',hx,hy]
  have hmax : entropy (push μ X) ≤ (R+ε)*l + u*n :=
    (extra_label hμ x c).trans (add_le_add (bound (by omega) hLow) A.small)
  let ν := fibre μ K
  let Z : Ω × Block n → Block n := Prod.snd + (V ∘ Prod.fst)
  have ne := fun w hw => (hK w hw).1
  have large (w : Ω × Block n) (hw : 0 < ν w) : (a-u)*n ≤ P.score A.q n (Z w).val := by
    obtain ⟨hp,hz⟩ := (fibre_pos w).mp hw
    exact (hK _ hp).2.2.2.2 _ hz
  have hHigh : P.Near a e n (push ν Z) := by
    refine ⟨(hμ.fibre ne).push Z,A.high,A.q,?_⟩
    intro z hz
    obtain ⟨w,hw,rfl⟩ := supported_push hz
    exact (hle n).trans (large w hw)
  obtain ⟨hν,_,hU,hI,hZ⟩ := fibre_transfer hμ X V A.J ne
    (fun w hw => (hK w hw).2.1) (fun w hw => (hK w hw).2.2.1)
    (fun w hw => (hK w hw).2.2.2.1) dec hmin hmax (bound (by omega) hHigh)
  have huδ : u ≤ δ := by dsimp [ε] at huε; linarith only [huε,hδ]
  have hn0 := Nat.cast_nonneg (α:=ℝ) n
  refine det hν Prod.snd (V ∘ Prod.fst) (X ∘ Prod.fst) A.q (by omega) hU
    (hI.trans (mul_le_mul_of_nonneg_right huδ hn0)) (hZ.trans ?_) ?_
  · rw [Nat.cast_add]
    have hln : (l:ℝ) ≤ n := by exact_mod_cast hn
    have hδ' : δ = 8*ε := by dsimp [ε]; ring
    rw [hδ']
    linarith only [mul_le_mul_of_nonneg_left hln hε.le,mul_le_mul_of_nonneg_right huε hn0,
      mul_nonneg hε.le hn0]
  · intro w hw
    exact (mul_le_mul_of_nonneg_right (sub_le_sub_left huδ a) hn0).trans (large w hw)

end Price
end
end Extreme
