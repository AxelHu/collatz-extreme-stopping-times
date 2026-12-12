import ExtremeStopping.Entropy.Advantage

/-! # Entropy after sparse selection inside finite fibres -/
set_option autoImplicit false
noncomputable section
namespace CollatzEntropyBlock
open Finset Real
open scoped Classical
variable {Ω α β γ δ : Type*} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]

/-- Uniform on a finite set. The empty set contributes zero mass
and will only be used at null inputs. -/
def unifSet (s : Finset α) (x : α) : ℝ :=
  if x ∈ s then (s.card : ℝ)⁻¹ else 0

omit [Fintype α] in
theorem unifSet_nonneg (s : Finset α) (x : α) : 0 ≤ unifSet s x := by
  unfold unifSet
  split <;> positivity

omit [Fintype α] in
theorem unifSet_pos {s : Finset α} {x : α} : 0 < unifSet s x ↔ x ∈ s := by
  by_cases hx : x ∈ s
  · have h : 0 < s.card := card_pos.mpr ⟨x,hx⟩
    rw [unifSet,if_pos hx]
    exact iff_of_true (by positivity) hx
  · simp [unifSet,hx]

theorem unifSet_prob {s : Finset α} (hs : s.Nonempty) : Prob (unifSet s) := by
  have h : 0 < s.card := card_pos.mpr hs
  refine ⟨unifSet_nonneg s,?_⟩
  simp only [unifSet,←sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
  exact mul_inv_cancel₀ (by positivity)

theorem entropy_unifSet {s : Finset α} (hs : s.Nonempty) :
    entropy (unifSet s) = log s.card := by
  calc
    _ = ∑ x, unifSet s x * log s.card := by
      apply sum_congr rfl
      intro x _
      unfold unifSet
      split <;> simp [negMulLog_def,log_inv]
    _ = _ := by rw [←sum_mul,(unifSet_prob hs).2,one_mul]

theorem entropy_support {p : α → ℝ} (hp : Prob p) {s : Finset α}
    (supp : ∀ x, 0 < p x → x ∈ s) : entropy p ≤ log s.card := by
  have hs : s.Nonempty := by
    by_contra h
    have z (x : α) : p x = 0 := le_antisymm
      (not_lt.mp (fun hx => h ⟨x,supp x hx⟩)) (hp.1 x)
    have e := hp.2
    simp [z] at e
  have hu := unifSet_prob hs
  have bound : 0 ≤ ∑ x, toll (p x) (unifSet s x) 1 := by
    apply sum_nonneg
    intro x _
    exact (toll_spec (hp.1 x) (hu.1 x) zero_le_one
      (fun hx => ⟨unifSet_pos.mpr (supp x hx),one_pos⟩)).1
  have logterm : ∑ x, p x * log (unifSet s x) = -log s.card := by
    calc
      _ = ∑ x, p x * (-log s.card) := by
        apply sum_congr rfl
        intro x _
        rcases (hp.1 x).eq_or_lt with h|h
        · simp [←h]
        · rw [unifSet,if_pos (supp x h),log_inv]
      _ = _ := by rw [←sum_mul,hp.2,one_mul]
  simp only [toll,log_one,mul_zero,sub_zero,mul_one,sum_sub_distrib,sum_add_distrib,
    sum_neg_distrib,hp.2,hu.2,logterm] at bound
  unfold entropy
  linarith

/-- Entropy controlled by an alphabet depending on the history,
with no requirements on null fibres. -/
theorem cond_support {μ : Ω → ℝ} (hμ : Prob μ) (U : Ω → α) (X : Ω → γ)
    (J : γ → Finset α) (supp : ∀ i, 0 < μ i → U i ∈ J (X i)) :
    cond μ U X ≤ ∑ i, μ i * log (J (X i)).card := by
  rw [cond_average hμ,←sum_push_mul μ X (fun a => log (J a).card)]
  apply sum_le_sum
  intro a _
  rcases ((hμ.push X).1 a).eq_or_lt with h|h
  · rw [←h,zero_mul,zero_mul]
  apply mul_le_mul_of_nonneg_left _ h.le
  apply entropy_support ((hμ.given X a).push U)
  intro x hx
  by_contra bad
  have eq : push (given μ X a) U x = 0 := by
    apply sum_eq_zero
    intro i _
    by_cases he : U i=x
    · rw [if_pos he]
      apply (mul_eq_zero.mp (show push μ X a * given μ X a i = 0 from ?_)).resolve_left h.ne'
      rw [given_mul hμ]
      split
      · rename_i e
        exact le_antisymm (not_lt.mp (fun hi => bad (by rw [←he,←e]; exact supp i hi))) (hμ.1 i)
      · rfl
    · rw [if_neg he]
  exact hx.ne' eq

/-- Conditional information written as entropy lost when V is revealed. -/
theorem info_chain (μ : Ω → ℝ) (U : Ω → α) (V : Ω → β) (X : Ω → γ) :
    condInfo μ U V X = cond μ U X - cond μ U (pair V X) := by
  have e : cond μ (pair U V) X = cond μ (pair V U) X := by
    apply cond_fibers
    intro i j
    simp only [pair,Prod.mk.injEq,and_comm]
  change cond μ U X + cond μ V X - cond μ (pair U V) X = _
  rw [e,cond_pair]
  ring

/-- Sample the original input first, then a uniform element of K.
The expression is total even when K is empty at a null input. -/
def fibre (μ : Ω → ℝ) (K : Ω → Finset α) (z : Ω × α) :=
  μ z.1 * unifSet (K z.1) z.2

variable {μ : Ω → ℝ} {K : Ω → Finset α}

omit [Fintype Ω] [Fintype α] in
theorem fibre_pos (z : Ω × α) :
    0 < fibre μ K z ↔ 0 < μ z.1 ∧ z.2 ∈ K z.1 := by
  unfold fibre
  rw [←unifSet_pos,mul_pos_iff]
  exact or_iff_left (fun h => not_lt_of_ge (unifSet_nonneg _ _) h.2)

theorem fibre_sum (hμ : Prob μ) (ne : ∀ i, 0 < μ i → (K i).Nonempty) (i : Ω) :
    ∑ x, fibre μ K (i,x) = μ i := by
  rcases (hμ.1 i).eq_or_lt with h|h
  · simp [fibre,←h]
  · simp only [fibre,←mul_sum,(unifSet_prob (ne i h)).2,mul_one]

theorem Prob.fibre (hμ : Prob μ) (ne : ∀ i, 0 < μ i → (K i).Nonempty) :
    Prob (fibre μ K) := by
  refine ⟨fun z => mul_nonneg (hμ.1 z.1) (unifSet_nonneg _ _),?_⟩
  rw [Fintype.sum_prod_type]
  simp only [fibre_sum hμ ne,hμ.2]

theorem fibre_fst (hμ : Prob μ) (ne : ∀ i, 0 < μ i → (K i).Nonempty) :
    push (fibre μ K) Prod.fst = μ := by
  funext i
  unfold push
  rw [Fintype.sum_prod_type,sum_comm]
  simpa only [sum_ite_eq',mem_univ,if_true] using fibre_sum hμ ne i

omit [Fintype γ] in
theorem fibre_marginal (hμ : Prob μ) (ne : ∀ i, 0 < μ i → (K i).Nonempty) (X : Ω → γ) :
    push (fibre μ K) (X ∘ Prod.fst) = push μ X := by
  rw [←push_comp,fibre_fst hμ ne]

theorem fibre_given (hμ : Prob μ) (ne : ∀ i, 0 < μ i → (K i).Nonempty)
    {i : Ω} (hi : 0 < μ i) :
    push (given (fibre μ K) Prod.fst i) Prod.snd = unifSet (K i) := by
  funext x
  apply mul_left_cancel₀ hi.ne'
  have eq := given_joint (hμ.fibre ne) Prod.snd Prod.fst i x
  rw [fibre_fst hμ ne] at eq
  rw [←eq]
  unfold law2 push
  rw [Fintype.sum_prod_type]
  simp [pair,ite_and,fibre]

theorem fibre_entropy (hμ : Prob μ) (ne : ∀ i, 0 < μ i → (K i).Nonempty) :
    cond (fibre μ K) Prod.snd Prod.fst = ∑ i, μ i * log (K i).card := by
  rw [cond_average (hμ.fibre ne),fibre_fst hμ ne]
  apply sum_congr rfl
  intro i _
  rcases (hμ.1 i).eq_or_lt with h|h
  · rw [←h,zero_mul,zero_mul]
  · rw [fibre_given hμ ne h,entropy_unifSet (ne i h)]

theorem fibre_cond_lower (hμ : Prob μ) (ne : ∀ i, 0 < μ i → (K i).Nonempty)
    (Y : Ω → δ) :
    (∑ i, μ i * log (K i).card) ≤ cond (fibre μ K) Prod.snd (Y ∘ Prod.fst) := by
  rw [←fibre_entropy hμ ne]
  exact cond_refine (hμ.fibre ne) Prod.snd (C:=Y ∘ Prod.fst) (D:=Prod.fst)
    (fun _ _ h => congrArg Y h)

theorem fibre_cond_upper (hμ : Prob μ) (ne : ∀ i, 0 < μ i → (K i).Nonempty)
    (X : Ω → γ) (J : γ → Finset α) (sub : ∀ i, 0 < μ i → K i ⊆ J (X i)) :
    cond (fibre μ K) Prod.snd (X ∘ Prod.fst) ≤ ∑ i, μ i * log (J (X i)).card := by
  have upper := cond_support (hμ.fibre ne) Prod.snd (X ∘ Prod.fst) J
    (fun z hz => sub z.1 (fibre_pos z |>.mp hz).1 (fibre_pos z |>.mp hz).2)
  refine upper.trans_eq ?_
  exact (sum_push_mul (fibre μ K) Prod.fst (fun i => log (J (X i)).card)).symm.trans
    (by rw [fibre_fst hμ ne])

/-- Averaged estimates. The conditional information is paid for by
the expected log thinning factor, not the worst-case factor. -/
theorem fibre_average (hμ : Prob μ) (X : Ω → γ) (V : Ω → β) (J : γ → Finset α)
    (ne : ∀ i, 0 < μ i → (K i).Nonempty) (sub : ∀ i, 0 < μ i → K i ⊆ J (X i)) :
    (∑ i, μ i * log (K i).card) ≤ cond (fibre μ K) Prod.snd (X ∘ Prod.fst) ∧
    cond (fibre μ K) Prod.snd (X ∘ Prod.fst) ≤ ∑ i, μ i * log (J (X i)).card ∧
    condInfo (fibre μ K) Prod.snd (V ∘ Prod.fst) (X ∘ Prod.fst) ≤
      ∑ i, μ i * (log (J (X i)).card - log (K i).card) := by
  have hi := fibre_cond_upper hμ ne X J sub
  refine ⟨fibre_cond_lower hμ ne X,hi,?_⟩
  simp only [info_chain,mul_sub,sum_sub_distrib]
  exact sub_le_sub hi (fibre_cond_lower hμ ne (pair V X))

/-- Convert bounds valid only on the support into expectation bounds. -/
theorem support_average_le (hμ : Prob μ) {f : Ω → ℝ} {b : ℝ}
    (h : ∀ i, 0 < μ i → f i ≤ b) : ∑ i, μ i * f i ≤ b := by
  calc
    _ ≤ ∑ i, μ i * b := by
      apply sum_le_sum
      intro i _
      rcases (hμ.1 i).eq_or_lt with hi|hi
      · rw [←hi,zero_mul,zero_mul]
      exact mul_le_mul_of_nonneg_left (h i hi) hi.le
    _ = _ := by rw [←sum_mul,hμ.2,one_mul]

variable {κ ε : ℝ}

theorem fibre_bounds (hμ : Prob μ) (X : Ω → γ) (V : Ω → β) (J : γ → Finset α)
    (ne : ∀ i, 0 < μ i → (K i).Nonempty) (sub : ∀ i, 0 < μ i → K i ⊆ J (X i))
    (many : ∀ i, 0 < μ i → κ ≤ log (K i).card)
    (thin : ∀ i, 0 < μ i → log (J (X i)).card ≤ log (K i).card + ε) :
    κ ≤ cond (fibre μ K) Prod.snd (X ∘ Prod.fst) ∧
    condInfo (fibre μ K) Prod.snd (V ∘ Prod.fst) (X ∘ Prod.fst) ≤ ε := by
  obtain ⟨lo,_,hi⟩ := fibre_average hμ X V J ne sub
  constructor
  · have h := support_average_le (f:=fun i => -log (K i).card) hμ
      (fun i hi => neg_le_neg (many i hi))
    simp only [mul_neg,sum_neg_distrib,neg_le_neg_iff] at h
    exact h.trans lo
  · exact hi.trans (support_average_le hμ (fun i h => by linarith [thin i h]))

/-- We only need the decoder to work on the support of the input. -/
theorem entropy_inj_on (hμ : Prob μ) (X : Ω → γ)
    (inj : ∀ i j, 0 < μ i → 0 < μ j → X i=X j → i=j) :
    entropy (push μ X) = entropy μ := by
  rw [entropy_formula]
  apply sum_congr rfl
  intro i _
  rcases (hμ.1 i).eq_or_lt with hi|hi
  · simp [←hi]
  have eq : push μ X (X i) = μ i := by
    unfold push
    rw [sum_eq_single i]
    · simp
    · intro j _ hj
      split
      · rename_i he
        exact le_antisymm (not_lt.mp fun h => hj (inj j i h hi he)) (hμ.1 j)
      · rfl
    · simp
  rw [eq,negMulLog_def]
  ring

/-- One-stop version of the entropy estimates. The good set can
depend on the entire input. Only the enclosing alphabet J must be
chosen from X alone. No positivity hypotheses off the support. -/
theorem fibre_transfer {G : Type*} [Fintype G] [Add G]
    {K : Ω → Finset G} (hμ : Prob μ) (X : Ω → γ) (V : Ω → G) (J : γ → Finset G)
    (ne : ∀ i, 0 < μ i → (K i).Nonempty) (sub : ∀ i, 0 < μ i → K i ⊆ J (X i))
    (many : ∀ i, 0 < μ i → κ ≤ log (K i).card)
    (thin : ∀ i, 0 < μ i → log (J (X i)).card ≤ log (K i).card + ε)
    (decode : ∀ i j, 0 < μ i → 0 < μ j → X i=X j → V i=V j → i=j)
    {a b c : ℝ} (orig : a ≤ entropy μ) (low : entropy (push μ X) ≤ b)
    (high : entropy (push (fibre μ K) (Prod.snd + (V ∘ Prod.fst))) ≤ c) :
    let ν := fibre μ K
    let C := X ∘ Prod.fst
    let W := V ∘ Prod.fst
    Prob ν ∧ push ν Prod.fst=μ ∧
    κ ≤ cond ν Prod.snd C ∧ condInfo ν Prod.snd W C ≤ ε ∧
    cond ν (Prod.snd + W) C - cond ν W C ≤ c+b-a := by
  have hν := hμ.fibre ne
  obtain ⟨lo,info⟩ := fibre_bounds hμ X V J ne sub many thin
  have xy : a ≤ entropy (push μ (pair X V)) := by
    rw [entropy_inj_on hμ (pair X V)]
    · exact orig
    intro i j hi hj eq
    exact decode i j hi hj (congrArg Prod.fst eq) (congrArg Prod.snd eq)
  rw [←fibre_marginal hμ ne] at xy low
  have e := entropy_transfer hν (X ∘ Prod.fst) (V ∘ Prod.fst) (V ∘ Prod.fst)
    (Prod.snd + (V ∘ Prod.fst)) (fun _ _ _ h => h) xy low high
  exact ⟨hν,fibre_fst hμ ne,lo,info,e.2.2⟩

end CollatzEntropyBlock
end
