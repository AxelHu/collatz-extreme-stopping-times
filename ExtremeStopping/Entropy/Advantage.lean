import ExtremeStopping.Entropy.Grid
import ExtremeStopping.Entropy.Rate

/-! # Entropy transfer and the saving on a good grid -/
set_option autoImplicit false
noncomputable section
namespace CollatzEntropyBlock
open Finset Real
open scoped Classical
variable {Ω α β γ δ : Type*} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]

theorem cond_nonneg {μ : Ω → ℝ} (hμ : Prob μ) (U : Ω → α) (C : Ω → γ) :
    0 ≤ cond μ U C := by
  rw [cond_average hμ]
  exact sum_nonneg fun a _ => mul_nonneg ((hμ.push C).1 a)
    (entropy_nonneg ((hμ.given C a).push U))

theorem cond_unit {μ : Ω → ℝ} (hμ : Prob μ) (U : Ω → α) :
    cond μ U (fun _ => ()) = entropy (push μ U) := by
  have h : entropy (push μ (fun _ => ())) = 0 := by
    simp [entropy,push,hμ.2]
  unfold cond
  rw [h,sub_zero]
  apply entropy_fibers
  simp

theorem cond_le_entropy {μ : Ω → ℝ} (hμ : Prob μ) (U : Ω → α) (C : Ω → γ) :
    cond μ U C ≤ entropy (push μ U) := by
  rw [←cond_unit hμ]
  exact cond_refine hμ U (fun _ _ _ => rfl)

/-- A deterministic image cannot increase entropy. -/
theorem entropy_factor {μ : Ω → ℝ} (hμ : Prob μ) {U : Ω → α} {V : Ω → β}
    (factor : ∀ i j, U i=U j → V i=V j) :
    entropy (push μ V) ≤ entropy (push μ U) := by
  have h : entropy (push μ (pair U V)) = entropy (push μ U) := by
    apply entropy_fibers
    intro i j
    simp only [pair,Prod.mk.injEq]
    exact ⟨fun e => e.1,fun e => ⟨e,factor i j e⟩⟩
  rw [←h]
  exact sub_nonneg.mp (cond_nonneg hμ U V)

/-- General form of (6). Only reconstruction of Y from X,V is
needed, so an injection depending on X suffices. -/
theorem entropy_transfer {μ : Ω → ℝ} (hμ : Prob μ)
    (X : Ω → α) (Y : Ω → β) (V : Ω → γ) (Z : Ω → δ)
    (decode : ∀ i j, X i=X j → V i=V j → Y i=Y j) {a b c : ℝ}
    (xy : a ≤ entropy (push μ (pair X Y)))
    (x : entropy (push μ X) ≤ b) (z : entropy (push μ Z) ≤ c) :
    a-b ≤ cond μ V X ∧ cond μ Z X ≤ c ∧ cond μ Z X - cond μ V X ≤ c+b-a := by
  have h : entropy (push μ (pair X Y)) ≤ entropy (push μ (pair V X)) := by
    apply entropy_factor hμ
    intro i j
    simp only [pair,Prod.mk.injEq]
    exact fun e => ⟨e.2,decode i j e.2 e.1⟩
  have lo : a-b ≤ cond μ V X := sub_le_sub (xy.trans h) x
  have hi := (cond_le_entropy hμ Z X).trans z
  exact ⟨lo,hi,by linarith⟩

/-- Disintegration of an arbitrary score on a finite conditioning space. -/
theorem score_average {μ : Ω → ℝ} (hμ : Prob μ) (W : Ω → α) (C : Ω → γ)
    (f : γ → α → ℝ) :
    ∑ i, μ i * f (C i) (W i) =
      ∑ a, push μ C a * ∑ z, push (given μ C a) W z * f a z := by
  simp only [sum_push_mul (given μ C _) W,mul_sum,←mul_assoc,given_mul hμ]
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun a i => (if C i=a then μ i else 0)*f a (W i))]
  simp [ite_mul]

/-- L¹ error tested against any bounded nonnegative score.
The uniform bound uses a sum rather than a quotient to avoid
artificial assumptions about alphabet size. -/
theorem score_near {p : α → ℝ} (hp : Prob p) {M B ε : ℝ} (hm : 0 ≤ M)
    (h : distUnif p < ε) (f : α → ℝ)
    (box : ∀ z, 0 ≤ f z ∧ f z ≤ M)
    (avg : ∑ z, f z ≤ Fintype.card α * B) :
    ∑ z, p z * f z ≤ B + M * ε := by
  haveI : Nonempty α := by
    by_contra! hn
    have t := hp.2
    simp at t
  have card : 0 < (Fintype.card α : ℝ) := by positivity
  let u := (Fintype.card α : ℝ)⁻¹
  have av : u * (∑ z, f z) ≤ B :=
    (inv_mul_le_iff₀ card).mpr avg
  have diff : (∑ z, p z * f z) - u * (∑ z, f z) ≤ M * distUnif p := by
    rw [distUnif,mul_sum,mul_sum,←sum_sub_distrib]
    apply sum_le_sum
    intro z _
    rw [←sub_mul,mul_comm M]
    exact mul_le_mul (le_abs_self _) (box z).2 (box z).1 (abs_nonneg _)
  linarith [mul_le_mul_of_nonneg_left h.le hm]

theorem score_max {p : α → ℝ} (hp : Prob p) {M : ℝ} (f : α → ℝ)
    (box : ∀ z, f z ≤ M) : ∑ z, p z * f z ≤ M := by
  calc
    _ ≤ ∑ z, p z * M := sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (box z) (hp.1 z)
    _ = _ := by rw [←sum_mul,hp.2,one_mul]

variable {D n : ℕ}

/-- A pointwise upper estimate for an entire conditioned location.
Only positive-mass histories must satisfy the score hypotheses. -/
theorem location_bound {μ : Ω → ℝ} (hμ : Prob μ) (W : Ω → Block D)
    (C : Ω → γ) (f : γ → Block D → ℝ) {M B ε : ℝ} (hm : 0 ≤ M)
    (box : ∀ a, 0 < push μ C a → ∀ z, 0 ≤ f a z ∧ f a z ≤ M)
    (avg : ∀ a, 0 < push μ C a → ∑ z, f a z ≤ Fintype.card (Block D) * B) :
    ∑ i, μ i * f (C i) (W i) ≤ M - nearUniform μ W C ε * (M - B - M*ε) := by
  rw [score_average hμ]
  let g (a : γ) : ℝ := if distUnif (push (given μ C a) W) < ε then 1 else 0
  calc
    _ ≤ ∑ a, push μ C a * (M - g a * (M-B-M*ε)) := by
      apply sum_le_sum
      intro a _
      rcases ((hμ.push C).1 a).eq_or_lt with h|h
      · rw [←h,zero_mul,zero_mul]
      apply mul_le_mul_of_nonneg_left _ h.le
      unfold g
      split
      · rename_i hl
        apply (score_near ((hμ.given C a).push W) hm hl _ (box a h) (avg a h)).trans_eq
        ring
      · simpa only [zero_mul,sub_zero] using
          score_max ((hμ.given C a).push W) (f a) (fun z => (box a h z).2)
    _ = _ := by
      simp only [mul_sub,←mul_assoc,sum_sub_distrib,←sum_mul,(hμ.push C).2,one_mul,
        g,nearUniform]

abbrev History (n : ℕ) (γ : Type*) := (Block n × Block n) × γ

/-- The grid is selected before any scores are supplied.
In particular the score may be designed after seeing the offset. -/
def Savings (D : ℕ) (κ ε : ℝ) (μ : Ω → ℝ) (U V : Ω → Block n) (C : Ω → γ)
    (s : Finset ℕ) : Prop :=
  ∀ {M B : ℝ}, 0 ≤ M → B+M*ε ≤ M → ∀ f : ℕ → History n γ → Block D → ℝ,
    (∀ i ∈ s, ∀ a, 0 < push μ (hist i U V C) a → ∀ z, 0 ≤ f i a z ∧ f i a z ≤ M) →
    (∀ i ∈ s, ∀ a, 0 < push μ (hist i U V C) a →
      ∑ z, f i a z ≤ Fintype.card (Block D) * B) →
    ∑ i ∈ s, ∑ ω, μ ω * f i (hist i U V C ω) (window D i ((U+V) ω)) ≤
      s.card * (M - κ/(8*log 3)*(M-B-M*ε))

variable {κ ε : ℝ} {μ : Ω → ℝ} {U V : Ω → Block n} {C : Ω → γ} {s : Finset ℕ}

theorem savings_of_near (hμ : Prob μ)
    (good : κ/(8*log 3)*s.card ≤
      ∑ i ∈ s, nearUniform μ (window D i ∘ (U+V)) (hist i U V C) ε) :
    Savings D κ ε μ U V C s := by
  intro M B hm saving f box avg
  have p : 0 ≤ M-B-M*ε := by linarith
  calc
    _ ≤ ∑ i ∈ s, (M - nearUniform μ (window D i ∘ (U+V)) (hist i U V C) ε *
        (M-B-M*ε)) := by
      apply sum_le_sum
      intro i hi
      exact location_bound hμ _ _ _ hm (box i hi) (avg i hi)
    _ ≤ _ := by
      rw [sum_sub_distrib,sum_const,nsmul_eq_mul,←sum_mul]
      linarith [mul_le_mul_of_nonneg_right good p]

theorem GridGood.advantage (g : GridGood D κ ε μ U V C) (hμ : Prob μ) :
    ∃ r < D, (grid (n+1-D) D r).Nonempty ∧
      Savings D κ ε μ U V C (grid (n+1-D) D r) := by
  obtain ⟨r,hr,ne,good⟩ := g
  exact ⟨r,hr,ne,savings_of_near hμ good⟩

/-- Any unit-affine residual action is a permitted permutation. -/
def unitAffine (u : (Block D)ˣ) (b : Block D) : Equiv.Perm (Block D) :=
  (Units.mulLeft u).trans (Equiv.addRight b)

@[simp] theorem unitAffine_apply (u : (Block D)ˣ) (b z : Block D) :
    unitAffine u b z = (u : Block D) * z + b := rfl

omit [Fintype γ]

/-- Randomized residual coordinates. ν i a is any probability law of
prior choices given history a. Crucially its argument does not
include the current trits. It can also encode fresh independent
coins. The permutation and the score may depend on all these choices. -/
theorem Savings.coins {τ : Type*} [Fintype τ] (g : Savings D κ ε μ U V C s)
    {M B : ℝ} (hm : 0 ≤ M) (saving : B+M*ε ≤ M)
    (ν : ℕ → History n γ → τ → ℝ)
    (e : ℕ → History n γ → τ → Equiv.Perm (Block D))
    (f : ℕ → History n γ → τ → Block D → ℝ)
    (law : ∀ i ∈ s, ∀ a, 0 < push μ (hist i U V C) a → Prob (ν i a))
    (box : ∀ i ∈ s, ∀ a, 0 < push μ (hist i U V C) a → ∀ t z,
      0 ≤ f i a t z ∧ f i a t z ≤ M)
    (avg : ∀ i ∈ s, ∀ a, 0 < push μ (hist i U V C) a → ∀ t,
      ∑ z, f i a t z ≤ Fintype.card (Block D) * B) :
    ∑ i ∈ s, ∑ ω, μ ω * (∑ t,
      ν i (hist i U V C ω) t *
      f i (hist i U V C ω) t (e i (hist i U V C ω) t (window D i ((U+V) ω)))) ≤
      s.card * (M - κ/(8*log 3)*(M-B-M*ε)) := by
  let F := fun i a z => ∑ t, ν i a t * f i a t (e i a t z)
  apply g hm saving F
  · intro i hi a ha z
    have h := law i hi a ha
    exact ⟨sum_nonneg (fun t _ => mul_nonneg (h.1 t) (box i hi a ha t _).1),
      score_max h (fun t => f i a t (e i a t z)) (fun t => (box i hi a ha t _).2)⟩
  · intro i hi a ha
    unfold F
    rw [sum_comm]
    simp only [←mul_sum,Equiv.sum_comp]
    exact score_max (law i hi a ha) (fun t => ∑ z, f i a t z) (avg i hi a ha)

/-- A shared random tape independent of the original experiment,
with the expectation taken outside the entire grid sum. The
permutation may encode the residual after any lower choices that
are deterministic given the lower history and the tape. -/
theorem Savings.tape {τ : Type*} [Fintype τ] (g : Savings D κ ε μ U V C s)
    {M B : ℝ} (hm : 0 ≤ M) (saving : B+M*ε ≤ M)
    {ν : τ → ℝ} (law : Prob ν)
    (e : ℕ → History n γ → τ → Equiv.Perm (Block D))
    (f : ℕ → History n γ → τ → Block D → ℝ)
    (box : ∀ i ∈ s, ∀ a, 0 < push μ (hist i U V C) a → ∀ t z,
      0 ≤ f i a t z ∧ f i a t z ≤ M)
    (avg : ∀ i ∈ s, ∀ a, 0 < push μ (hist i U V C) a → ∀ t,
      ∑ z, f i a t z ≤ Fintype.card (Block D) * B) :
    ∑ t, ν t * (∑ i ∈ s, ∑ ω, μ ω *
      f i (hist i U V C ω) t (e i (hist i U V C ω) t (window D i ((U+V) ω)))) ≤
      s.card * (M - κ/(8*log 3)*(M-B-M*ε)) := by
  apply score_max law
  intro t
  apply g hm saving (fun i a z => f i a t (e i a t z))
  · exact fun i hi a ha z => box i hi a ha t _
  · intro i hi a ha
    rw [Equiv.sum_comp]
    exact avg i hi a ha t

end CollatzEntropyBlock
end
