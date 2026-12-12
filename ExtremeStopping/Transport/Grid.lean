import ExtremeStopping.Transport.Price

/-!
# Recovering the score from the positive increments on one offset

A grid leaves fewer than D low and fewer than D high trits. The bound
only charges increases in the score; there is no dropped negative term.
-/

namespace Extreme
open CollatzEntropyBlock Real Finset Filter
open scoped Classical
noncomputable section

private theorem image_grid {D r n : ℕ} (hr : r < D) :
    grid (n+1-D) D r = (range ((n-r)/D)).image (fun j => r+j*D) := by
  ext i
  rw [grid,mem_filter,mem_range,mem_image]
  have hp : 0 < D := by omega
  constructor
  · rintro ⟨hi,hir⟩
    refine ⟨i/D,mem_range.mpr ?_,?_⟩
    · rw [← Nat.succ_le_iff,Nat.le_div_iff_mul_le hp,Nat.succ_mul]
      have h := Nat.mod_add_div i D
      rw [mul_comm D] at h
      omega
    · rw [mul_comm,← hir,Nat.mod_add_div]
  · rintro ⟨j,hj,rfl⟩
    have ht := Nat.mul_le_mul_right D (mem_range.mp hj)
    have hd := Nat.div_mul_le_self (n-r) D
    refine ⟨?_,by rw [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hr]⟩
    rw [Nat.succ_mul] at ht
    omega

theorem grid_window {D r n i : ℕ} (h : i ∈ grid (n+1-D) D r) : i+D ≤ n := by
  have := mem_range.mp (mem_filter.mp h).1
  omega

theorem grid_card {D r n : ℕ} (hr : r < D) :
    (grid (n+1-D) D r).card * D ≤ n := by
  rw [image_grid hr]
  have h := Nat.mul_le_mul_right D (card_image_le (s := range ((n-r)/D))
    (f := fun j => r+j*D))
  rw [card_range] at h
  exact (h.trans (Nat.div_mul_le_self _ _)).trans (Nat.sub_le _ _)

theorem grid_telescope {D r n : ℕ} (hr : r < D) (hn : r ≤ n)
    (f : ℕ → ℝ) {C : ℝ} (hc : 0 < C) (home : f 0 = 0)
    (step : ∀ {i j : ℕ}, i ≤ j → f j ≤ f i + C*((j:ℝ)-i)) :
    f n ≤ 2*C*D + ∑ i ∈ grid (n+1-D) D r, (f (i+D)-f i) := by
  have hp : 0 < D := by omega
  let m := (n-r)/D
  let g (j : ℕ) := f (r+j*D)
  have hsum : ∑ i ∈ grid (n+1-D) D r, (f (i+D)-f i) = g m - g 0 := by
    rw [image_grid hr,sum_image]
    · simpa only [g,Nat.succ_mul,add_assoc] using sum_range_sub g m
    · intro i _ j _ h
      exact Nat.eq_of_mul_eq_mul_right hp (Nat.add_left_cancel h)
  have he := Nat.div_add_mod (n-r) D
  rw [mul_comm D] at he
  have hb := Nat.mod_lt (n-r) hp
  have htl : r + m*D ≤ n := by unfold m; omega
  have htr : (n:ℝ) ≤ (↑(r+m*D):ℝ)+D := by
    exact_mod_cast (show n ≤ (r+m*D)+D by unfold m; omega)
  have hrl : (r:ℝ) ≤ D := by exact_mod_cast hr.le
  have h0 := step (Nat.zero_le r)
  rw [home,Nat.cast_zero] at h0
  rw [hsum]
  simp only [g,zero_mul,add_zero]
  linarith only [step htl,h0,mul_le_mul_of_nonneg_left htr hc.le,
    mul_le_mul_of_nonneg_left hrl hc.le]

namespace Price
variable {τ : Type} (P : Price τ) {n D : ℕ} {γ Ω : Type}

def lowerRead (i : ℕ) (a : History n γ) : ℕ :=
  (a.1.1.val + a.1.2.val) % 3^i

theorem lowerRead_hist {i : ℕ} (hi : i ≤ n) (U V : Ω → Block n) (C : Ω → γ) (w : Ω) :
    lowerRead i (hist i U V C w) ≡ ((U+V) w).val [MOD 3^i] := by
  simp only [lowerRead,hist,CollatzEntropyBlock.pair,Function.comp_apply,bottom_val,
    Pi.add_apply,ZMod.val_add,Nat.ModEq,Nat.mod_mod,Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 3 hi)]
  rw [← Nat.add_mod]

variable [Fintype Ω]

theorem score_control {k ε M B : ℝ} {r : ℕ} (hr : r < D) (hn : D ≤ n)
    {μ : Ω → ℝ} (hμ : Prob μ) {U V : Ω → Block n} {C : Ω → γ}
    (hG : Savings D k ε μ U V C (grid (n+1-D) D r))
    (hM : 0 ≤ M) (hB : B + M*ε ≤ M)
    (t : τ)
    (box : ∀ i x, (∀ z, P.gain D t i x z ≤ M) ∧
      ∑ z, P.gain D t i x z ≤ Fintype.card (Block D) * B) :
    ∑ w, μ w * P.score t n ((U+V) w).val ≤ 2*P.C*D +
      (grid (n+1-D) D r).card * (M - k/(8*log 3)*(M-B-M*ε)) := by
  let s := grid (n+1-D) D r
  let f : ℕ → History n γ → Block D → ℝ := fun i a => P.gain D t i (lowerRead i a)
  have hf := hG hM hB f
    (fun i _ a _ z => ⟨le_max_left _ _, (box i (lowerRead i a)).1 z⟩)
    (fun i _ a _ => (box i (lowerRead i a)).2)
  let g (i : ℕ) (w : Ω) := f i (hist i U V C w) (window D i ((U+V) w))
  have hw (w : Ω) : P.score t n ((U+V) w).val ≤ 2*P.C*D + ∑ i ∈ s, g i w := by
    let x := ((U+V) w).val
    refine (grid_telescope hr (hr.le.trans hn) (fun i => P.score t i x)
      P.pos (P.base t x) (fun hij => P.steps hij t x)).trans (add_le_add_right ?_ _)
    apply sum_le_sum
    intro i hi
    exact P.gain_window t i _ _ (lowerRead_hist (by have := grid_window hi; omega) U V C w)
  calc
    _ ≤ ∑ w, μ w * (2*P.C*D + ∑ i ∈ s, g i w) :=
      sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hw w) (hμ.1 w)
    _ = 2*P.C*D + ∑ i ∈ s, ∑ w, μ w * g i w := by
      simp only [mul_add,sum_add_distrib,←sum_mul,hμ.2,one_mul,mul_sum]
      rw [sum_comm]
    _ ≤ _ := add_le_add_right hf _

/-- Information close to equality forces at least one non-extreme sum.
The same strengths and cutoff work for every table and every finite
probability space, provided n is large. -/
theorem detect {a : ℝ} (ha : 0 < a) (h : P.Saving a) {k : ℝ} (hk : 0 < k) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ {n : ℕ} {Ω γ : Type} [Fintype Ω] [Fintype γ]
      {μ : Ω → ℝ} (_ : Prob μ) (U V : Ω → Block n) (C : Ω → γ) (t : τ),
      N ≤ n → k*n ≤ cond μ U C → condInfo μ U V C ≤ δ*n →
      cond μ (U+V) C - cond μ V C ≤ δ*n →
      ¬ (∀ w, 0 < μ w → (a-δ)*n ≤ P.score t n ((U+V) w).val) := by
  obtain ⟨g,hg,good⟩ := h
  let ρ := k/(8*log 3)
  have hl := log_pos (by norm_num : (1:ℝ)<3)
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  let e := min (a/4) (ρ*g/8)
  have he : 0 < e := by dsimp [e]; positivity
  have ea : e ≤ a/4 := min_le_left _ _
  have eg : e ≤ ρ*g/8 := min_le_right _ _
  obtain ⟨D,hD,hf⟩ := good e he
  let ε := g / (2*(a+e))
  have hp : 0 < ε := by dsimp [ε]; positivity
  have heq : (a+e)*ε = g/2 := by
    unfold ε
    field_simp
  obtain ⟨d,hd,L,hg'⟩ := finite_grid.{0,0} hD hk hp
  let δ := min e d
  have hδ : 0 < δ := lt_min he hd
  have hδe : δ ≤ e := min_le_left _ _
  have hδd : δ ≤ d := min_le_right _ _
  obtain ⟨T,hT⟩ := exists_nat_gt (2*P.C*D/e)
  refine ⟨δ,hδ,max T (max L D),?_⟩
  intro n Ω γ _ _ μ hμ U V C t hn hu hi hz allHigh
  have hTn : T ≤ n := by omega
  have hcost : 2*P.C*D < e*n := by
    rw [mul_comm e]
    exact (div_lt_iff₀ he).mp (hT.trans_le (by exact_mod_cast hTn))
  have hn' : (0:ℝ)<n := by exact_mod_cast (show 0 < n by omega)
  have ht := mul_le_mul_of_nonneg_right hδd hn'.le
  have g0 := hg' hμ U V C (by omega) hu (hi.trans ht)
    (by linarith only [hz,ht])
  obtain ⟨r,hr,_,gs⟩ := g0.advantage hμ
  let M := (a+e)*D
  let B := (a-g)*D
  have Mpos : 0 ≤ M := by dsimp [M]; positivity
  have hEq : M*ε = g/2*D := by dsimp [M]; rw [mul_right_comm,heq]
  have hgap : g/2*D ≤ M-B-M*ε := by
    rw [hEq]
    dsimp [M,B]
    linarith only [mul_nonneg he.le (Nat.cast_nonneg (α:=ℝ) D)]
  have saving : B+M*ε ≤ M := by linarith only [hgap,show 0 ≤ g/2*(D:ℝ) by positivity]
  have cap : M - ρ*(M-B-M*ε) ≤ (a-2*e)*D := by
    have h0 : M = (a+e)*D := rfl
    linarith only [mul_le_mul_of_nonneg_left hgap hρ.le, h0,
       mul_le_mul_of_nonneg_right eg (Nat.cast_nonneg (α:=ℝ) D),
       mul_nonneg he.le (Nat.cast_nonneg (α:=ℝ) D)]
  have hc := P.score_control hr (by omega) hμ gs Mpos saving t (hf t)
  let J := (grid (n+1-D) D r).card
  have charge : (J:ℝ) * (M-ρ*(M-B-M*ε)) ≤ (a-2*e)*n := by
    have hnum : (J:ℝ)*D ≤ n := by exact_mod_cast grid_card (n:=n) hr
    linarith only [mul_le_mul_of_nonneg_left cap (Nat.cast_nonneg (α:=ℝ) J),
      mul_le_mul_of_nonneg_left hnum (show 0 ≤ a-2*e by linarith only [ea,ha])]
  have bot : (a-δ)*n ≤ ∑ w, μ w * P.score t n ((U+V) w).val := by
    calc
      _ = ∑ w, μ w * ((a-δ)*n) := by rw [←sum_mul,hμ.2,one_mul]
      _ ≤ _ := by
        apply sum_le_sum
        intro w _
        by_cases hw : 0 < μ w
        · exact mul_le_mul_of_nonneg_left (allHigh w hw) hw.le
        · rw [le_antisymm (le_of_not_gt hw) (hμ.1 w),zero_mul,zero_mul]
  change _ ≤ 2*P.C*D + J*(M-ρ*(M-B-M*ε)) at hc
  linarith only [bot,hc,charge,hcost,mul_le_mul_of_nonneg_right hδe hn'.le]

end Price
end
end Extreme
