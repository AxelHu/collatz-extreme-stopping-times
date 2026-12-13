import FiveTree.Entropy.Chain

/-! # Entropy on base-five block grids -/
set_option autoImplicit false
noncomputable section
namespace FiveEntropy
open Finset Real
open scoped Classical
variable {Ω α β γ δ : Type*} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]

variable {n i D : ℕ}

/-- Low digits, zero-padded in the original alphabet, so that all
positions have the same type of conditioning history. -/
def bottom (i : ℕ) (x : Block n) : Block n := ↑(x.val % 5^i)

/-- D consecutive digits, starting just above the i low digits. -/
def window (D i : ℕ) (x : Block n) : Block D := ↑(x.val / 5^i)

@[simp] theorem bottom_val (i : ℕ) (x : Block n) : (bottom i x).val = x.val % 5^i := by
  rw [bottom,ZMod.val_natCast,Nat.mod_eq_of_lt ((Nat.mod_le _ _).trans_lt x.val_lt)]

@[simp] theorem bottom_all (x : Block n) : bottom n x = x := by
  rw [bottom,Nat.mod_eq_of_lt x.val_lt,ZMod.natCast_zmod_val]

@[simp] theorem bottom_zero (x : Block n) : bottom 0 x = 0 := by
  simp [bottom,Nat.mod_one]

theorem bottom_eq (i : ℕ) (x y : Block n) :
    bottom i x=bottom i y ↔ x.val % 5^i=y.val % 5^i := by
  rw [←(ZMod.val_injective _).eq_iff,bottom_val,bottom_val]

theorem bottom_split (i D : ℕ) (x y : Block n) :
    bottom (i+D) x=bottom (i+D) y ↔
      (bottom i x,window D i x)=(bottom i y,window D i y) := by
  rw [bottom_eq,pow_add,Prod.mk.injEq,bottom_eq,←(ZMod.val_injective _).eq_iff,
    window,window,ZMod.val_natCast,ZMod.val_natCast]
  constructor
  · intro h
    exact ⟨by rw [← Nat.mod_mul_right_mod x.val (5^i) (5^D),h,Nat.mod_mul_right_mod],
      by rw [← Nat.mod_mul_right_div_self,h,Nat.mod_mul_right_div_self]⟩
  · rintro ⟨h,k⟩
    rw [Nat.mod_mul,Nat.mod_mul (x:=y.val),h,k]

theorem lowDigit_window (hD : 1 ≤ D) (i : ℕ) (x : Block n) :
    lowDigit (window D i x)=window 1 i x := by
  rw [lowDigit_map hD,window,map_natCast]
  rfl

theorem bottom_add (hi : i ≤ n) {x y x' y' : Block n}
    (h : bottom i x=bottom i x') (k : bottom i y=bottom i y') :
    bottom i (x+y)=bottom i (x'+y') := by
  rw [bottom_eq] at h k ⊢
  rw [ZMod.val_add,ZMod.val_add,Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 5 hi),
      Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 5 hi),Nat.add_mod,h,k,←Nat.add_mod]

theorem quotient_sum (a b t : ℕ) (ht : 0 < t) :
    (a+b)/t = a/t+b/t+(a%t+b%t)/t := by
  have e : a+b = a%t+b%t+t*(a/t+b/t) := by
    rw [mul_add]
    linarith [Nat.mod_add_div a t,Nat.mod_add_div b t]
  conv => lhs; rw [e,Nat.add_mul_div_left _ _ ht]
  rw [add_comm]

/-- The carry into a full block is a function of the two lower strings. -/
def carry (D i : ℕ) (c : (Block n × Block n) × γ) : Block D :=
  ↑((c.1.1.val+c.1.2.val)/5^i)

omit [Fintype γ] in
theorem window_add (hi : i+D ≤ n) (x y : Block n) (c : γ) :
    window D i (x+y) =
      window D i y + (window D i x + carry D i ((bottom i x,bottom i y),c)) := by
  have h : window D i (x+y) = ((↑((x.val+y.val)/5^i)) : Block D) := by
    apply ZMod.val_injective
    unfold window
    rw [ZMod.val_natCast,ZMod.val_natCast,← Nat.mod_mul_right_div_self,
        ←pow_add,ZMod.val_add,Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 5 hi),
        pow_add,Nat.mod_mul_right_div_self]
  rw [h,quotient_sum _ _ _ (by positivity)]
  simp only [carry,bottom_val,window,Nat.cast_add]
  abel

theorem cond_const (μ : Ω → ℝ) (C : Ω → γ) (a : α) :
    cond μ (fun _ => a) C = 0 := by
  apply sub_eq_zero.mpr
  apply entropy_fibers
  simp

theorem cond_bound {μ : Ω → ℝ} (hμ : Prob μ) [Nonempty α] (X : Ω → α) (C : Ω → γ) :
    cond μ X C ≤ log ↑(Fintype.card α) := by
  rw [cond_average hμ]
  calc
    _ ≤ ∑ a, push μ C a * log ↑(Fintype.card α) := by
      apply sum_le_sum
      intro a _
      exact mul_le_mul_of_nonneg_left (entropy_le_log_card ((hμ.given C a).push X))
        ((hμ.push C).1 a)
    _ = _ := by rw [←sum_mul,(hμ.push C).2,one_mul]

theorem condInfo_fibers (μ : Ω → ℝ) (C : Ω → γ)
    {X Y : Ω → α} {X' Y' : Ω → β}
    (h : ∀ i j, X i=X j ↔ X' i=X' j) (k : ∀ i j, Y i=Y j ↔ Y' i=Y' j) :
    condInfo μ X Y C = condInfo μ X' Y' C := by
  unfold condInfo
  rw [cond_fibers μ C h,cond_fibers μ C k]
  congr 1
  apply cond_fibers
  simp only [Prod.mk.injEq,h,k,implies_true]

/-- The history for a window starting at digit i (low digit is 0). -/
def hist (i : ℕ) (U V : Ω → Block n) (C : Ω → γ) :=
  pair (pair (bottom i ∘ U) (bottom i ∘ V)) C

def phi (μ : Ω → ℝ) (U V : Ω → Block n) (C : Ω → γ) (i : ℕ) :=
  potential μ (bottom i ∘ U) (bottom i ∘ V) (bottom i ∘ (U+V)) C

def psi (μ : Ω → ℝ) (U V : Ω → Block n) (C : Ω → γ) (i : ℕ) :=
  reserve μ (bottom i ∘ U) (bottom i ∘ V) C

theorem phi_zero (μ : Ω → ℝ) (U V : Ω → Block n) (C : Ω → γ) :
    phi μ U V C 0=0 := by
  simp [phi,potential,condInfo,Function.comp_def,cond_const]

theorem psi_zero (μ : Ω → ℝ) (U V : Ω → Block n) (C : Ω → γ) :
    psi μ U V C 0=0 := by
  simp [psi,reserve,condInfo,Function.comp_def,cond_const]

theorem phi_all (μ : Ω → ℝ) (U V : Ω → Block n) (C : Ω → γ) :
    phi μ U V C n=potential μ U V (U+V) C := by
  simp [phi,Function.comp_def]
  rfl

theorem psi_all (μ : Ω → ℝ) (U V : Ω → Block n) (C : Ω → γ) :
    psi μ U V C n=reserve μ U V C := by
  simp [psi,Function.comp_def]

omit [Fintype Ω] in
theorem split_fiber (i D : ℕ) (U : Ω → Block n) (a b : Ω) :
    pair (bottom i ∘ U) (window D i ∘ U) a = pair (bottom i ∘ U) (window D i ∘ U) b ↔
      (bottom (i+D) ∘ U) a=(bottom (i+D) ∘ U) b :=
  (bottom_split i D _ _).symm

theorem window_budget {μ : Ω → ℝ} (hμ : Prob μ) (U V : Ω → Block n) (C : Ω → γ)
    (hi : i ≤ n) (D : ℕ) :
    potential μ (window D i ∘ U) (window D i ∘ V) (window D i ∘ (U+V)) (hist i U V C) ≤
       phi μ U V C (i+D) - phi μ U V C i ∧
    psi μ U V C (i+D) - psi μ U V C i ≤ cond μ (window D i ∘ U) (hist i U V C) := by
  have h := budget_step hμ (bottom i ∘ U) (bottom i ∘ V) (bottom i ∘ (U+V))
    (window D i ∘ U) (window D i ∘ V) (window D i ∘ (U+V)) C
    (fun a b hx hy => bottom_add hi (x:=U a) (y:=V a) (x':=U b) (y':=V b) hx hy)
  dsimp only at h
  unfold potential reserve at h
  rw [cond_fibers μ C (split_fiber i D U),cond_fibers μ C (split_fiber i D V),
      cond_fibers μ C (split_fiber i D (U+V)),
      condInfo_fibers μ C (split_fiber i D U) (split_fiber i D V)] at h
  exact h

theorem phi_mono {μ : Ω → ℝ} (hμ : Prob μ) (U V : Ω → Block n) (C : Ω → γ)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ n) :
    phi μ U V C i ≤ phi μ U V C j := by
  obtain ⟨D,rfl⟩ := Nat.exists_eq_add_of_le hij
  apply sub_nonneg.mp
  apply le_trans _ (window_budget hμ U V C (hij.trans hj) D).1
  apply potential_nonneg hμ (carry D i)
  exact fun a => window_add hj (U a) (V a) (C a)

/-- Summing every overlapping interval counts at most D copies
of the budget, without fixing a preferred grid. -/
theorem sum_differences (f : ℕ → ℝ) (m D : ℕ) :
    ∑ i ∈ range m, (f (i+D)-f i) = ∑ j ∈ range D, (f (j+m)-f j) := by
  rw [sum_sub_distrib,sum_sub_distrib]
  have h := sum_range_add f D m
  rw [Nat.add_comm D m,sum_range_add f m D] at h
  simp only [Nat.add_comm D,Nat.add_comm m] at h
  linarith

def grid (m D r : ℕ) := (range m).filter fun i => i % D = r

theorem choose_grid {m D : ℕ} (hD : 1 ≤ D) (hm : D ≤ m) (f : ℕ → ℝ) {ρ : ℝ}
    (h : ρ * ↑m ≤ ∑ i ∈ range m, f i) :
    ∃ r < D, (grid m D r).Nonempty ∧ ρ * ↑(grid m D r).card ≤ ∑ i ∈ grid m D r, f i := by
  have hp : 0 < D := hD
  have sum : ∑ r ∈ range D, ∑ i ∈ grid m D r, (f i-ρ) =
      ∑ i ∈ range m, (f i-ρ) := by
    simp only [grid,sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    simp only [sum_ite_eq,if_pos (mem_range.mpr (Nat.mod_lt i hp))]
  by_contra! bad
  have slt (r : ℕ) (hr : r ∈ range D) : (∑ i ∈ grid m D r, (f i-ρ)) < 0 := by
    have hr' := mem_range.mp hr
    have mem : r ∈ grid m D r :=
      mem_filter.mpr ⟨mem_range.mpr (hr'.trans_le hm),Nat.mod_eq_of_lt hr'⟩
    have b := bad r hr' ⟨r,mem⟩
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_comm]
    exact sub_neg.mpr b
  have e := sum_neg slt (nonempty_range_iff.mpr hp.ne')
  rw [sum,sum_sub_distrib,sum_const,nsmul_eq_mul,card_range,mul_comm] at e
  exact (not_lt_of_ge h) (sub_neg.mp e)

variable {m : ℕ}

theorem loss_sum {μ : Ω → ℝ} (hμ : Prob μ) (U V : Ω → Block n) (C : Ω → γ)
    (hd : 1 ≤ D) (hm : n+1 = m+D) :
    ∑ i ∈ range m,
      potential μ (window D i ∘ U) (window D i ∘ V) (window D i ∘ (U+V)) (hist i U V C)
    ≤ D * potential μ U V (U+V) C := by
  calc
    _ ≤ ∑ i ∈ range m, (phi μ U V C (i+D)-phi μ U V C i) := by
      apply sum_le_sum
      intro i hi
      have h := mem_range.mp hi
      exact (window_budget hμ U V C (by omega : i ≤ n) D).1
    _ = ∑ j ∈ range D, (phi μ U V C (j+m)-phi μ U V C j) :=
      sum_differences (phi μ U V C) m D
    _ ≤ ∑ _j ∈ range D, potential μ U V (U+V) C := by
      apply sum_le_sum
      intro j hj
      have h := mem_range.mp hj
      have a := phi_mono hμ U V C (i:=j+m) (by omega : j+m ≤ n) le_rfl
      have b := phi_mono hμ U V C (Nat.zero_le j) (by omega)
      rw [phi_zero] at b
      rw [phi_all] at a
      exact (sub_le_self _ b).trans a
    _ = _ := by rw [sum_const,nsmul_eq_mul,card_range]

theorem lowDigit_sum {μ : Ω → ℝ} (hμ : Prob μ) (U V : Ω → Block n) (C : Ω → γ)
    (hd : 1 ≤ D) (hm : n+1 = m+D) :
    reserve μ U V C - (↑(D-1) : ℝ)*log 5 ≤
      ∑ i ∈ range m, cond μ (lowDigit ∘ window D i ∘ U) (hist i U V C) := by
  let f (i : ℕ) := cond μ (window 1 i ∘ U) (hist i U V C)
  have total : reserve μ U V C ≤ ∑ i ∈ range n, f i := by
    calc
      _ = ∑ i ∈ range n, (psi μ U V C (i+1)-psi μ U V C i) := by
        rw [sum_range_sub,psi_all,psi_zero,sub_zero]
      _ ≤ _ := by
        apply sum_le_sum
        intro i hi
        exact (window_budget hμ U V C (mem_range.mp hi).le 1).2
  have tail : (∑ i ∈ range (D-1), f (m+i)) ≤ ↑(D-1)*log 5 := by
    calc
      _ ≤ ∑ _i ∈ range (D-1), log (5:ℝ) := by
        apply sum_le_sum
        intro i _
        unfold f
        apply (cond_bound hμ _ _).trans_eq
        simp [Block,ZMod.card]
      _ = _ := by rw [sum_const,nsmul_eq_mul,card_range]
  have add : (∑ i ∈ range n, f i) =
      (∑ i ∈ range m, f i) + ∑ i ∈ range (D-1), f (m+i) := by
    rw [←sum_range_add,show m+(D-1)=n by omega]
  have bound : reserve μ U V C - ↑(D-1)*log 5 ≤ ∑ i ∈ range m, f i := by
    linarith
  refine bound.trans_eq ?_
  apply sum_congr rfl
  intro i _
  simp only [f,Function.comp_def,lowDigit_window hd]

/-- Fraction of good block-history pairs on at least one offset.
The grid contains precisely the starts i with i+D ≤ n and i%D=r.
The tolerance is in L¹, so also bounds ordinary total variation. -/
def GridGood (D : ℕ) (κ ε : ℝ) (μ : Ω → ℝ) (U V : Ω → Block n) (C : Ω → γ) : Prop :=
  ∃ r < D, (grid (n+1-D) D r).Nonempty ∧
    κ/(8*log 5) * ↑(grid (n+1-D) D r).card ≤ ∑ i ∈ grid (n+1-D) D r,
      nearUniform μ (window D i ∘ (U+V)) (hist i U V C) ε

universe u v

theorem grid_budget (hD : 1 ≤ D) {κ ε : ℝ} (hk : 0 < κ) (he : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧
      ∀ {n m : ℕ} {Ω : Type u} {γ : Type v} [Fintype Ω] [Fintype γ] {μ : Ω → ℝ}
        (_ : Prob μ) (U V : Ω → Block n) (C : Ω → γ),
        n+1=m+D → D ≤ m →
        κ/2 * m + ↑(D-1)*log 5 ≤ reserve μ U V C →
        D * potential μ U V (U+V) C ≤ η * m →
        GridGood D κ ε μ U V C := by
  obtain ⟨η,hη,good⟩ := flat_family.{u,v,0} hD hk he
  refine ⟨η,hη,?_⟩
  intro n m Ω γ _ _ μ hμ U V C hm hDm budget extra
  haveI : Nonempty (Fin m) := ⟨⟨0,by omega⟩⟩
  let X (i : ℕ) := window D i ∘ U
  let Y (i : ℕ) := window D i ∘ V
  let W (i : ℕ) := window D i ∘ (U+V)
  let H (i : ℕ) := hist i U V C
  have plus (i : Fin m) (a : Ω) : W i a = Y i a + (X i a + carry D i (H i a)) :=
    window_add (by omega : (i : ℕ)+D ≤ n) (U a) (V a) (C a)
  have first : κ/2 * Fintype.card (Fin m) ≤
      ∑ i : Fin m, cond μ (lowDigit ∘ X i) (H i) := by
    rw [Fintype.card_fin,Fin.sum_univ_eq_sum_range (fun i => cond μ (lowDigit ∘ X i) (H i))]
    exact (le_sub_iff_add_le.mpr budget).trans (lowDigit_sum hμ U V C hD hm)
  have bound : (∑ i : Fin m, potential μ (X i) (Y i) (W i) (H i)) ≤
      η * Fintype.card (Fin m) := by
    rw [Fintype.card_fin,Fin.sum_univ_eq_sum_range (fun i => potential μ (X i) (Y i) (W i) (H i))]
    exact (loss_sum hμ U V C hD hm).trans extra
  have g := good hμ (fun i : Fin m => X i) (fun i => Y i) (fun i => W i) (fun i => H i)
      (fun i => carry D i) plus first bound
  rw [Fintype.card_fin,Fin.sum_univ_eq_sum_range (fun i => nearUniform μ (W i) (H i) ε)] at g
  unfold GridGood
  rw [show n+1-D=m by omega]
  exact choose_grid hD hDm (fun i => nearUniform μ (W i) (H i) ε) g

/-- Finitary form of (5), with δ and N chosen before n, the sample
space, its distribution, and the side alphabet. The positive
fraction κ/(8 log 5) is independent of the block length D. -/
theorem finite_grid (hD : 1 ≤ D) {κ ε : ℝ} (hk : 0 < κ) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ {n : ℕ} {Ω : Type u} {γ : Type v}
        [Fintype Ω] [Fintype γ] {μ : Ω → ℝ} (_ : Prob μ) (U V : Ω → Block n) (C : Ω → γ),
        N ≤ n → κ * n ≤ cond μ U C → condInfo μ U V C ≤ δ * n →
        cond μ (U+V) C ≤ cond μ V C + δ * n →
        GridGood D κ ε μ U V C := by
  obtain ⟨η,hη,good⟩ := grid_budget.{u,v} hD hk he
  obtain ⟨N,hN⟩ := exists_nat_gt (4 * ↑(D-1)*log 5 / κ)
  let δ := min (κ/4) (η/(6*D))
  have dp : 0 < (D : ℝ) := by exact_mod_cast (show 0 < D from hD)
  have dpos : 0 < δ := by unfold δ; positivity
  refine ⟨δ,dpos,max (2*D) N,?_⟩
  intro n Ω γ _ _ μ hμ U V C hn hu hi hz
  obtain ⟨hd,hn'⟩ := max_le_iff.mp hn
  let m := n+1-D
  have hm : n+1=m+D := by dsimp [m]; omega
  have mn : (m : ℝ) ≤ n := by exact_mod_cast (show m ≤ n by omega)
  have nm : (n : ℝ) ≤ 2*m := by exact_mod_cast (show n ≤ 2*m by omega)
  apply good hμ U V C hm (by omega)
  · have tail : 4 * ↑(D-1)*log 5 ≤ n * κ :=
      (div_le_iff₀ hk).mp (hN.le.trans (by exact_mod_cast hn'))
    have small := mul_le_mul_of_nonneg_right (show δ ≤ κ/4 from min_le_left _ _)
      (Nat.cast_nonneg (α:=ℝ) n)
    unfold reserve
    linarith [mul_le_mul_of_nonneg_left mn hk.le]
  · have small := (le_div_iff₀ (by positivity : 0 < 6*(D:ℝ))).mp
      (show δ ≤ η/(6*D) from min_le_right _ _)
    have p : potential μ U V (U+V) C ≤ 3*δ*n := by unfold potential; linarith
    apply (mul_le_mul_of_nonneg_left p dp.le).trans
    linarith [mul_le_mul_of_nonneg_right small (Nat.cast_nonneg (α:=ℝ) n),
      mul_le_mul_of_nonneg_left nm hη.le]

end FiveEntropy
end
