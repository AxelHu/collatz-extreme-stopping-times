import ExtremeStopping.Entropy.Block

/-! # Finite conditional entropy and the two block budgets -/
set_option autoImplicit false
noncomputable section
namespace CollatzEntropyBlock
open Finset Real
open scoped Classical
variable {Ω α β γ δ : Type*} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]

def pair (U : Ω → α) (V : Ω → β) (ω : Ω) := (U ω,V ω)

def law2 (μ : Ω → ℝ) (U : Ω → α) (V : Ω → β) (a : α) (b : β) :=
  push μ (pair U V) (a,b)

theorem sum_push_mul (μ : Ω → ℝ) (U : Ω → α) (g : α → ℝ) :
    ∑ a, push μ U a * g a = ∑ ω, μ ω * g (U ω) := by
  unfold push
  simp only [sum_mul]
  rw [sum_comm]
  simp [ite_mul]

omit [Fintype β] in
theorem push_comp (μ : Ω → ℝ) (U : Ω → α) (g : α → β) :
    push (push μ U) g = push μ (g ∘ U) := by
  funext b
  have h := sum_push_mul μ U (fun x => if g x=b then 1 else 0)
  simpa [push, mul_ite] using h

theorem entropy_formula (μ : Ω → ℝ) (X : Ω → α) :
    entropy (push μ X) = ∑ i, μ i * (-log (push μ X (X i))) := by
  rw [←sum_push_mul μ X (fun x => -log (push μ X x))]
  simp only [entropy,negMulLog_def,mul_neg,neg_mul]

theorem entropy_fibers (μ : Ω → ℝ) {U : Ω → α} {V : Ω → β}
    (h : ∀ i j, U i=U j ↔ V i=V j) :
    entropy (push μ U) = entropy (push μ V) := by
  rw [entropy_formula μ U,entropy_formula μ V]
  apply sum_congr rfl
  intro i _
  simp only [push,h]

omit [Fintype α] in
theorem law2_row (μ : Ω → ℝ) (U : Ω → α) (V : Ω → β) :
    row (law2 μ U V) = push μ U := by
  funext a
  unfold row law2 push
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  by_cases h : U i=a <;> simp [pair,h]

omit [Fintype β] in
theorem law2_col (μ : Ω → ℝ) (U : Ω → α) (V : Ω → β) :
    col (law2 μ U V) = push μ V := by
  funext b
  unfold col law2 push
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  by_cases h : V i=b <;> simp [pair,h]

theorem Prob.law2 {μ : Ω → ℝ} (hμ : Prob μ) (U : Ω → α) (V : Ω → β) :
    Joint (law2 μ U V) :=
  ⟨fun a b => (hμ.push (pair U V)).1 (a,b),by rw [law2_row]; exact (hμ.push U).2⟩

theorem law2_entropy (μ : Ω → ℝ) (U : Ω → α) (V : Ω → β) :
    jointEntropy (law2 μ U V) = entropy (push μ (pair U V)) := by
  unfold jointEntropy entropy law2
  rw [Fintype.sum_prod_type]

/-- On a zero-mass fiber, use the original law. No change of variable or
averaging formula relies on positivity of all fibers. -/
def given (μ : Ω → ℝ) (C : Ω → γ) (a : γ) (i : Ω) : ℝ :=
  if push μ C a=0 then μ i else (if C i=a then μ i else 0) / push μ C a

theorem Prob.given {μ : Ω → ℝ} (hμ : Prob μ) (C : Ω → γ) (a : γ) :
    Prob (given μ C a) := by
  unfold CollatzEntropyBlock.given
  by_cases h : CollatzEntropyBlock.push μ C a=0
  · simpa only [h,if_true] using hμ
  simp only [h, if_false]
  constructor
  · intro i
    exact div_nonneg (by split; exact hμ.1 i; exact le_rfl) ((hμ.push C).1 a)
  · simp only [div_eq_mul_inv,←sum_mul]
    exact mul_inv_cancel₀ h

omit [Fintype γ] in
theorem given_mul {μ : Ω → ℝ} (hμ : Prob μ) (C : Ω → γ) (a : γ) (i : Ω) :
    push μ C a * given μ C a i = if C i=a then μ i else 0 := by
  unfold given
  split
  · rename_i h
    rw [h,zero_mul]
    have hn (w : Ω) : 0 ≤ if C w=a then μ w else 0 := by
      split; exact hμ.1 w; exact le_rfl
    have f : (if C i=a then μ i else 0) ≤ push μ C a :=
      single_le_sum (f:=fun w => if C w=a then μ w else 0) (fun w _ => hn w) (mem_univ i)
    exact le_antisymm (hn i) (f.trans h.le)
  · rename_i h
    rw [mul_div_cancel₀ _ h]

omit [Fintype α] [Fintype γ] in
theorem given_joint {μ : Ω → ℝ} (hμ : Prob μ) (U : Ω → α) (C : Ω → γ) (a : γ) (u : α) :
    law2 μ U C u a = push μ C a * push (given μ C a) U u := by
  unfold law2
  rw [show push (given μ C a) U u =
      ∑ i, if U i=u then given μ C a i else 0 from rfl,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_ite,given_mul hμ]
  simp [pair,ite_and]

theorem cond_average {μ : Ω → ℝ} (hμ : Prob μ) (U : Ω → α) (C : Ω → γ) :
    cond μ U C = ∑ a, push μ C a * entropy (push (given μ C a) U) := by
  change entropy (push μ (pair U C)) - entropy (push μ C) = _
  rw [←law2_entropy,jointEntropy,sum_comm,sub_eq_iff_eq_add]
  unfold entropy
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro a _
  simp only [given_joint hμ,negMulLog_mul,sum_add_distrib,←sum_mul,←mul_sum,
    ((hμ.given C a).push U).2,one_mul,add_comm]

theorem condInfo_average {μ : Ω → ℝ} (hμ : Prob μ) (U : Ω → α) (V : Ω → β) (C : Ω → γ) :
    condInfo μ U V C = ∑ a, push μ C a * mutInfo (law2 (given μ C a) U V) := by
  change cond μ U C + cond μ V C - cond μ (pair U V) C = _
  simp only [cond_average hμ,mutInfo,law2_row,law2_col,law2_entropy,mul_sub,mul_add,
    sum_add_distrib,sum_sub_distrib]

theorem condInfo_nonneg {μ : Ω → ℝ} (hμ : Prob μ) (U : Ω → α) (V : Ω → β) (C : Ω → γ) :
    0 ≤ condInfo μ U V C := by
  rw [condInfo_average hμ]
  exact sum_nonneg fun a _ =>
    mul_nonneg ((hμ.push C).1 a) (mutInfo_spec ((hμ.given C a).law2 U V)).1

theorem cond_fibers (μ : Ω → ℝ) {U : Ω → α} {V : Ω → β} (C : Ω → γ)
    (h : ∀ i j, U i=U j ↔ V i=V j) :
    cond μ U C = cond μ V C := by
  unfold cond
  congr 1
  apply entropy_fibers
  intro i j
  simp only [Prod.mk.injEq,h]

theorem cond_fibers_right (μ : Ω → ℝ) (U : Ω → α) {C : Ω → γ} {D : Ω → δ}
    (h : ∀ i j, C i=C j ↔ D i=D j) :
    cond μ U C = cond μ U D := by
  unfold cond
  rw [entropy_fibers μ h]
  congr 1
  apply entropy_fibers
  intro i j
  simp only [Prod.mk.injEq,h]

theorem cond_pair (μ : Ω → ℝ) (U : Ω → α) (V : Ω → β) (C : Ω → γ) :
    cond μ (pair U V) C = cond μ U C + cond μ V (pair U C) := by
  have h : entropy (push μ (pair (pair U V) C)) = entropy (push μ (pair V (pair U C))) := by
    apply entropy_fibers
    intro i j
    simp only [pair,Prod.mk.injEq]
    tauto
  change entropy (push μ (pair (pair U V) C)) - entropy (push μ C) =
    (entropy (push μ (pair U C)) - entropy (push μ C)) +
      (entropy (push μ (pair V (pair U C))) - entropy (push μ (pair U C)))
  rw [h]
  ring

/-- Extra information can only decrease conditional entropy. -/
theorem cond_refine {μ : Ω → ℝ} (hμ : Prob μ) (U : Ω → α) {C : Ω → γ} {D : Ω → δ}
    (h : ∀ i j, D i=D j → C i=C j) :
    cond μ U D ≤ cond μ U C := by
  have f := condInfo_nonneg hμ D U C
  change 0 ≤ cond μ D C + cond μ U C - cond μ (pair D U) C at f
  have e : cond μ U (pair D C) = cond μ U D := by
    apply cond_fibers_right
    intro i j
    simp only [pair,Prod.mk.injEq]
    exact ⟨fun k => k.1,fun k => ⟨k,h i j k⟩⟩
  rw [cond_pair,e] at f
  linarith

/-- Potential for the upper bound on the total local loss. -/
def potential (μ : Ω → ℝ) (U V Z : Ω → α) (C : Ω → γ) :=
  2*condInfo μ U V C + (cond μ Z C - cond μ V C)

/-- Companion potential for the lower bound on the sum of first-digit entropies. -/
def reserve (μ : Ω → ℝ) (U V : Ω → α) (C : Ω → γ) :=
  cond μ U C - condInfo μ U V C

/-- Chain rule, in a form that telescopes even with unequal block lengths.
H records the known low digits of both summands and the side data C.
The first inequality needs only that the old Z is known under H. -/
theorem budget_step {μ : Ω → ℝ} (hμ : Prob μ)
    (U V Z : Ω → α) (X Y W : Ω → β) (C : Ω → γ)
    (known : ∀ i j, U i=U j → V i=V j → Z i=Z j) :
    let H := pair (pair U V) C
    potential μ X Y W H ≤
      potential μ (pair U X) (pair V Y) (pair Z W) C - potential μ U V Z C ∧
    reserve μ (pair U X) (pair V Y) C - reserve μ U V C ≤ cond μ X H := by
  let H := pair (pair U V) C
  have a : cond μ X H ≤ cond μ X (pair U C) := by
    apply cond_refine hμ
    simp only [H,pair,Prod.mk.injEq]
    tauto
  have b : cond μ Y H ≤ cond μ Y (pair V C) := by
    apply cond_refine hμ
    simp only [H,pair,Prod.mk.injEq]
    tauto
  have c : cond μ W H ≤ cond μ W (pair Z C) := by
    apply cond_refine hμ
    simp only [H,pair,Prod.mk.injEq]
    exact fun i j h => ⟨known i j h.1.1 h.1.2,h.2⟩
  have jj : cond μ (pair (pair U X) (pair V Y)) C =
      cond μ (pair U V) C + cond μ (pair X Y) H := by
    rw [show H=pair (pair U V) C by rfl,←cond_pair]
    apply cond_fibers
    intro i j
    simp only [pair,Prod.mk.injEq]
    tauto
  have add : condInfo μ (pair U X) (pair V Y) C = condInfo μ U V C +
      cond μ X (pair U C) + cond μ Y (pair V C) - cond μ (pair X Y) H := by
    change cond μ (pair U X) C + cond μ (pair V Y) C -
      cond μ (pair (pair U X) (pair V Y)) C = _
    rw [jj,cond_pair μ U X,cond_pair μ V Y]
    rw [show condInfo μ U V C = cond μ U C + cond μ V C - cond μ (pair U V) C from rfl]
    ring
  have e : condInfo μ X Y H = cond μ X H + cond μ Y H - cond μ (pair X Y) H := rfl
  have non := condInfo_nonneg hμ X Y H
  change potential μ X Y W H ≤ _ ∧ _ ≤ cond μ X H
  unfold potential reserve
  rw [add,cond_pair μ Z W,cond_pair μ V Y,cond_pair μ U X]
  constructor <;> linarith

section Blocks

variable {D : ℕ}

def atHistory (μ : Ω → ℝ) (X Y : Ω → Block D) (C : Ω → γ) (a : γ) :=
  law2 (given μ C a) X Y

omit [Fintype γ] in
theorem history_shift {μ : Ω → ℝ} {X Y W : Ω → Block D} {C : Ω → γ}
    (c : γ → Block D) (plus : ∀ i, W i=Y i+(X i+c (C i)))
    {a : γ} (ha : push μ C a ≠ 0) :
    atHistory μ X W C a = shift (atHistory μ X Y C a) (c a) := by
  funext x z
  unfold atHistory shift law2 push
  apply sum_congr rfl
  intro i _
  by_cases h : C i=a
  · by_cases hx : X i=x
    · simp only [pair,Prod.mk.injEq,plus,h,hx,true_and]
      simp only [eq_sub_iff_add_eq]
    · simp [pair,hx]
  · have hz : given μ C a i = 0 := by simp [given,ha,h]
    simp [hz]

theorem potential_average {μ : Ω → ℝ} (hμ : Prob μ) {X Y W : Ω → Block D} {C : Ω → γ}
    (c : γ → Block D) (plus : ∀ i, W i=Y i+(X i+c (C i))) :
    potential μ X Y W C =
      ∑ a, push μ C a * loss (atHistory μ X Y C a) (c a) := by
  unfold potential
  rw [condInfo_average hμ,cond_average hμ,cond_average hμ,mul_sum,←sum_sub_distrib,
      ←sum_add_distrib]
  apply sum_congr rfl
  intro a _
  by_cases h : push μ C a=0
  · simp [h]
  rw [loss_eq,←history_shift c plus h]
  unfold atHistory
  rw [law2_col,law2_col]
  ring

theorem digit_average {μ : Ω → ℝ} (hμ : Prob μ) (X Y : Ω → Block D) (C : Ω → γ) :
    cond μ (trit ∘ X) C =
      ∑ a, push μ C a * entropy (digit (atHistory μ X Y C a)) := by
  rw [cond_average hμ]
  simp only [digit,atHistory,law2_row,push_comp]

theorem potential_nonneg {μ : Ω → ℝ} (hμ : Prob μ) {X Y W : Ω → Block D} {C : Ω → γ}
    (c : γ → Block D) (plus : ∀ i, W i=Y i+(X i+c (C i))) :
    0 ≤ potential μ X Y W C := by
  rw [potential_average hμ c plus]
  exact sum_nonneg fun a _ => mul_nonneg ((hμ.push C).1 a)
    (loss_nonneg ((hμ.given C a).law2 X Y) _)

def nearUniform (μ : Ω → ℝ) (W : Ω → Block D) (C : Ω → γ) (ε : ℝ) : ℝ :=
  ∑ a, push μ C a * (if distUnif (push (given μ C a) W) < ε then 1 else 0)

theorem uniform_average {μ : Ω → ℝ} {X Y W : Ω → Block D} {C : Ω → γ}
    (c : γ → Block D) (plus : ∀ i, W i=Y i+(X i+c (C i))) (ε : ℝ) :
    nearUniform μ W C ε = flatMass (push μ C) (atHistory μ X Y C) c ε := by
  apply sum_congr rfl
  intro a _
  by_cases h : push μ C a=0
  · simp [h]
  rw [←history_shift c plus h]
  unfold atHistory
  rw [law2_col]

end Blocks

section Mixture

variable {ι : Type*} [Fintype ι]

def mix (μ : Ω → ℝ) (C : ι → Ω → γ) (p : ι × γ) :=
  (Fintype.card ι : ℝ)⁻¹ * push μ (C p.1) p.2

theorem Prob.mix [Nonempty ι] {μ : Ω → ℝ} (hμ : Prob μ) (C : ι → Ω → γ) :
    Prob (mix μ C) := by
  constructor
  · intro p
    exact mul_nonneg (by positivity) ((hμ.push (C p.1)).1 p.2)
  · have nz : (Fintype.card ι : ℝ) ≠ 0 := by positivity
    rw [Fintype.sum_prod_type]
    simp only [CollatzEntropyBlock.mix,←mul_sum,(hμ.push _).2,mul_one,sum_const,
      card_univ,nsmul_eq_mul,mul_inv_cancel₀ nz]

theorem mix_sum (μ : Ω → ℝ) (C : ι → Ω → γ) (f : ι × γ → ℝ) :
    (∑ p, mix μ C p * f p) =
      (∑ i, ∑ a, push μ (C i) a * f (i,a)) / Fintype.card ι := by
  rw [Fintype.sum_prod_type,div_eq_inv_mul]
  simp only [mix,mul_sum,mul_assoc]

end Mixture

universe u v w

/-- Uniformly weighted mixture of locations, with arbitrary finite
history alphabets and arbitrary known carries at each location. -/
theorem flat_family {D : ℕ} (hD : 1 ≤ D) {κ ε : ℝ} (hk : 0 < κ) (he : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧
    ∀ {Ω : Type u} {γ : Type v} {ι : Type w} [Fintype Ω] [Fintype γ] [Fintype ι] [Nonempty ι]
      {μ : Ω → ℝ} (_ : Prob μ) (X Y W : ι → Ω → Block D) (C : ι → Ω → γ) (c : ι → γ → Block D),
      (∀ i ω, W i ω=Y i ω+(X i ω+c i (C i ω))) →
      κ/2 * Fintype.card ι ≤ ∑ i, cond μ (trit ∘ X i) (C i) →
      (∑ i, potential μ (X i) (Y i) (W i) (C i)) ≤ η * Fintype.card ι →
      κ/(8*log 3) * Fintype.card ι ≤ ∑ i, nearUniform μ (W i) (C i) ε := by
  obtain ⟨η,hη,good⟩ := good_fraction.{max v w} hD hk he
  refine ⟨η,hη,?_⟩
  intro Ω γ ι _ _ _ _ μ hμ X Y W C c plus first extra
  let p : ι × γ → Block D → Block D → ℝ := fun q =>
    atHistory μ (X q.1) (Y q.1) (C q.1) q.2
  let z : ι × γ → Block D := fun q => c q.1 q.2
  have law (q : ι × γ) : Joint (p q) := (hμ.given (C q.1) q.2).law2 _ _
  have pos : 0 < (Fintype.card ι : ℝ) := by positivity
  have fa : κ/2 ≤ ∑ q, mix μ C q * entropy (digit (p q)) := by
    rw [mix_sum]
    apply (le_div_iff₀ pos).mpr
    refine first.trans_eq ?_
    apply sum_congr rfl
    intro i _
    exact digit_average hμ (X i) (Y i) (C i)
  have ex : (∑ q, mix μ C q * loss (p q) (z q)) ≤ η := by
    rw [mix_sum]
    apply (div_le_iff₀ pos).mpr
    calc
      _ = ∑ i, potential μ (X i) (Y i) (W i) (C i) := by
        apply sum_congr rfl
        intro i _
        exact (potential_average hμ (c i) (plus i)).symm
      _ ≤ _ := extra
  have big := good (mix μ C) p z (hμ.mix C) law fa ex
  unfold flatMass at big
  rw [mix_sum] at big
  refine ((le_div_iff₀ pos).mp big).trans_eq ?_
  apply sum_congr rfl
  intro i _
  exact (uniform_average (c i) (plus i) ε).symm

end CollatzEntropyBlock
end
