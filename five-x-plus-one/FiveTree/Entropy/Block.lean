import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.ZMod.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# A finite conditional-block certificate for the inverse-tree entropy argument

Real-valued finite laws with explicit nonnegativity and normalization.
No assumptions about any Collatz orbit are used. A carry is a fixed
element of the local group once the preceding digits are known.
-/

set_option autoImplicit false

noncomputable section
namespace FiveEntropy
open Finset Real

variable {α β : Type*} [Fintype α] [Fintype β]

def Prob (p : α → ℝ) : Prop := (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1

def entropy (p : α → ℝ) : ℝ := ∑ x, negMulLog (p x)

def row (p : α → β → ℝ) (i : α) : ℝ := ∑ j, p i j

def col (p : α → β → ℝ) (j : β) : ℝ := ∑ i, p i j

def Joint (p : α → β → ℝ) : Prop := (∀ i j, 0 ≤ p i j) ∧ ∑ i, row p i = 1

def jointEntropy (p : α → β → ℝ) : ℝ := ∑ i, ∑ j, negMulLog (p i j)

def mutInfo (p : α → β → ℝ) : ℝ := entropy (row p) + entropy (col p) - jointEntropy p

theorem Joint.prob_row {p : α → β → ℝ} (hp : Joint p) : Prob (row p) :=
  ⟨fun i => sum_nonneg fun j _ => hp.1 i j,hp.2⟩

theorem Joint.prob_col {p : α → β → ℝ} (hp : Joint p) : Prob (col p) :=
  ⟨fun j => sum_nonneg fun i _ => hp.1 i j,by unfold col; rw [sum_comm]; exact hp.2⟩

theorem Prob.le_one {p : α → ℝ} (hp : Prob p) (x : α) : p x ≤ 1 := by
  rw [←hp.2]
  exact single_le_sum (f:=p) (fun i _ => hp.1 i) (mem_univ x)

theorem Joint.le_row {p : α → β → ℝ} (hp : Joint p) (i : α) (j : β) :
    p i j ≤ row p i :=
  single_le_sum (f:=p i) (fun j _ => hp.1 i j) (mem_univ j)

theorem Joint.le_col {p : α → β → ℝ} (hp : Joint p) (i : α) (j : β) :
    p i j ≤ col p j :=
  single_le_sum (f:=fun x => p x j) (fun x _ => hp.1 x j) (mem_univ i)

/-- Gibbs divergence for one cell, with the two marginal logs kept
separate. The +ab-p correction sums to zero. -/
def toll (p a b : ℝ) : ℝ :=
  -negMulLog p - p*log a - p*log b + a*b - p

theorem toll_spec {p a b : ℝ} (hp : 0 ≤ p) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (supp : 0 < p → 0 < a ∧ 0 < b) :
    0 ≤ toll p a b ∧ (toll p a b = 0 ↔ p=a*b) := by
  rcases hp.eq_or_lt with h|h
  · subst p
    simp [toll,mul_nonneg ha hb,eq_comm]
  obtain ⟨a0,b0⟩ := supp h
  by_cases e : p=a*b
  · have f : toll p a b=0 := by
      unfold toll
      simp only [e,negMulLog_def,log_mul a0.ne' b0.ne']
      ring
    exact ⟨f.ge,iff_of_true f e⟩
  have ne : a*b/p ≠ 1 := fun z => e (div_eq_one_iff_eq h.ne' |>.mp z).symm
  have k := log_lt_sub_one_of_pos (by positivity : 0 < a*b/p) ne
  rw [log_div (by positivity) h.ne',log_mul a0.ne' b0.ne'] at k
  have t := (lt_div_iff₀ h).mp (lt_sub_iff_add_lt.mp k)
  have pos : 0 < toll p a b := by
    rw [toll,negMulLog_def]
    linarith
  exact ⟨pos.le,iff_of_false pos.ne' e⟩

theorem sum_toll {p : α → β → ℝ} (hp : Joint p) :
    (∑ i, ∑ j, toll (p i j) (row p i) (col p j)) = mutInfo p := by
  have hl : (∑ i, ∑ j, p i j * log (row p i)) = -entropy (row p) := by
    simp only [entropy,negMulLog_eq_neg,←sum_mul,sum_neg_distrib,neg_neg,row]
  have hr : (∑ i, ∑ j, p i j * log (col p j)) = -entropy (col p) := by
    rw [sum_comm]
    simp only [entropy,negMulLog_eq_neg,←sum_mul,sum_neg_distrib,neg_neg,col]
  have hprod : (∑ i, ∑ j, row p i * col p j) = 1 := by
    simp only [←mul_sum,hp.prob_col.2,mul_one,hp.2]
  have hsum : (∑ i, ∑ j, p i j) = 1 := hp.2
  simp only [toll,sum_sub_distrib,sum_add_distrib,sum_neg_distrib,hl,hr,hprod,hsum]
  unfold mutInfo jointEntropy
  ring

theorem mutInfo_spec {p : α → β → ℝ} (hp : Joint p) :
    0 ≤ mutInfo p ∧ (mutInfo p=0 ↔ ∀ i j, p i j = row p i * col p j) := by
  have cell (i : α) (j : β) :=
    toll_spec (hp.1 i j) (hp.prob_row.1 i) (hp.prob_col.1 j)
      (fun h => ⟨h.trans_le (hp.le_row i j), h.trans_le (hp.le_col i j)⟩)
  rw [←sum_toll hp]
  have a (i : α) := sum_nonneg (s:=univ) fun j _ => (cell i j).1
  refine ⟨sum_nonneg fun i _ => a i,?_⟩
  rw [sum_eq_zero_iff_of_nonneg (fun i _ => a i)]
  simp only [mem_univ,forall_true_left]
  apply forall_congr'
  intro i
  rw [sum_eq_zero_iff_of_nonneg (fun j _ => (cell i j).1)]
  simp only [mem_univ,forall_true_left, (cell i _).2]

theorem entropy_le_log_card [Nonempty α] {p : α → ℝ} (hp : Prob p) :
    entropy p ≤ log (Fintype.card α) := by
  let m := (Fintype.card α : ℝ)
  have hm : 0 < m := by unfold m; positivity
  have h : 0 ≤ ∑ x, toll (p x) m⁻¹ 1 := by
    apply sum_nonneg
    intro x _
    exact (toll_spec (hp.1 x) (by positivity) (by positivity)
      (fun _ => ⟨by positivity,by positivity⟩)).1
  simp only [toll,log_inv,log_one,mul_zero,sub_zero,mul_one,sum_sub_distrib,
    sum_add_distrib,sum_neg_distrib,←sum_mul,hp.2,one_mul,sum_const,card_univ,nsmul_eq_mul] at h
  change entropy p ≤ log m
  change 0 ≤ -entropy p - -log m + m*m⁻¹ - 1 at h
  rw [mul_inv_cancel₀ hm.ne'] at h
  linarith

open scoped Classical

/-- Pushforward of a finite real mass function. -/
def push (μ : α → ℝ) (f : α → β) (b : β) : ℝ :=
  ∑ i, if f i=b then μ i else 0

theorem Prob.push {μ : α → ℝ} (hp : Prob μ) (f : α → β) : Prob (push μ f) := by
  constructor
  · intro b
    apply sum_nonneg
    intro x _
    split
    · exact hp.1 x
    · exact le_rfl
  · unfold FiveEntropy.push
    rw [sum_comm]
    simpa using hp.2

variable {Ω γ : Type*} [Fintype Ω] [Fintype γ]

def cond (μ : Ω → ℝ) (U : Ω → α) (C : Ω → β) : ℝ :=
  entropy (push μ fun ω => (U ω,C ω)) - entropy (push μ C)

def condInfo (μ : Ω → ℝ) (U : Ω → α) (V : Ω → β) (C : Ω → γ) : ℝ :=
  cond μ U C + cond μ V C - cond μ (fun ω => (U ω,V ω)) C

/-- Positive entropy forces two support points in different fibers. -/
theorem split_fibers {μ : α → ℝ} (hp : Prob μ) (f : α → β)
    (hh : 0 < entropy (push μ f)) :
    ∃ i j, 0 < μ i ∧ 0 < μ j ∧ f i ≠ f j := by
  have pos : ∃ i, 0 < μ i := by
    by_contra h
    have a : ∀ i, μ i=0 := fun i => le_antisymm (not_lt.mp (fun hi => h ⟨i,hi⟩)) (hp.1 i)
    have b := hp.2
    simp [a] at b
  obtain ⟨i,hi⟩ := pos
  by_contra bad
  have one (b : β) : push μ f b = if f i=b then 1 else 0 := by
    unfold push
    calc
      _ = ∑ j, if f i=b then μ j else 0 := by
        apply sum_congr rfl
        intro j _
        rcases (hp.1 j).eq_or_lt with hz|hj
        · simp [←hz]
        · have he : f i=f j := by
            by_contra h
            exact bad ⟨i,j,hi,hj,h⟩
          rw [he]
      _ = _ := by split <;> simp_all only [sum_const_zero,hp.2]
  have e : entropy (push μ f)=0 := by
    apply sum_eq_zero
    intro b _
    rw [one]; split <;> simp
  exact hh.ne' e

section Shift

variable {G : Type*} [Fintype G] [AddCommGroup G]

/-- Change coordinates (U,V) ↦ (U,U+V+c), for known carry c. -/
def shift (p : G → G → ℝ) (c u z : G) : ℝ := p u (z-(u+c))

def loss (p : G → G → ℝ) (c : G) : ℝ := mutInfo p + mutInfo (shift p c)

theorem shift_row (p : G → G → ℝ) (c : G) : row (shift p c) = row p := by
  funext i
  exact (Equiv.subRight (i+c)).sum_comp (p i)

theorem Joint.shift {p : G → G → ℝ} (hp : Joint p) (c : G) :
    Joint (shift p c) :=
  ⟨fun i z => hp.1 i _,by rw [shift_row]; exact hp.2⟩

theorem shift_entropy (p : G → G → ℝ) (c : G) :
    jointEntropy (shift p c) = jointEntropy p := by
  apply sum_congr rfl
  intro i _
  exact (Equiv.subRight (i+c)).sum_comp (fun j => negMulLog (p i j))

theorem loss_eq (p : G → G → ℝ) (c : G) :
    loss p c = 2*mutInfo p + (entropy (col (shift p c)) - entropy (col p)) := by
  unfold loss mutInfo
  rw [shift_row,shift_entropy]
  ring

theorem loss_nonneg {p : G → G → ℝ} (hp : Joint p) (c : G) : 0 ≤ loss p c :=
  add_nonneg (mutInfo_spec hp).1 (mutInfo_spec (hp.shift c)).1

theorem loss_zero_period {p : G → G → ℝ} (hp : Joint p) {c i j : G}
    (e : loss p c=0) (hi : 0 < row p i) (hj : 0 < row p j) (z : G) :
    col (shift p c) (z+(i-j)) = col (shift p c) z := by
  obtain ⟨non,a⟩ := mutInfo_spec hp
  obtain ⟨non',b⟩ := mutInfo_spec (hp.shift c)
  unfold loss at e
  have indep := a.mp (by linarith)
  have indep' := b.mp (by linarith)
  have key (u : G) (hu : 0 < row p u) (w : G) :
      col (shift p c) w = col p (w-(u+c)) := by
    apply mul_left_cancel₀ hu.ne'
    have eq := indep' u w
    rw [shift_row,shift,indep] at eq
    exact eq.symm
  rw [key i hi,key j hj,show z+(i-j)-(i+c) = z-(j+c) by abel]

end Shift

/-- A block encoded from its least significant digit. -/
abbrev Block (D : ℕ) := ZMod (5^D)

variable {D : ℕ}

def lowDigit (x : Block D) : ZMod 5 := (x.val : ZMod 5)

def digit (p : Block D → Block D → ℝ) : ZMod 5 → ℝ := push (row p) lowDigit

def distUnif (p : α → ℝ) : ℝ := ∑ x, |p x - (Fintype.card α : ℝ)⁻¹|

theorem digit_le {p : Block D → Block D → ℝ} (hp : Joint p) :
    entropy (digit p) ≤ log 5 := by
  have h := entropy_le_log_card (hp.prob_row.push lowDigit)
  rw [ZMod.card] at h
  norm_num at h
  exact h

theorem lowDigit_map (hD : 1 ≤ D) (x : Block D) :
    lowDigit x = (ZMod.castHom (Nat.pow_dvd_pow 5 hD) (ZMod 5)) x := by
  let f : Block D →+* ZMod 5 := ZMod.castHom (Nat.pow_dvd_pow 5 hD) (ZMod 5)
  show lowDigit x=f x
  calc
    _ = f (x.val : Block D) := by rw [map_natCast]; rfl
    _ = _ := by rw [ZMod.natCast_zmod_val]

theorem lowDigit_unit (hD : 1 ≤ D) {i j : Block D} (ne : lowDigit i ≠ lowDigit j) :
    ∃ u : (Block D)ˣ, (u : Block D) = i-j := by
  have dif : lowDigit (i-j) ≠ 0 := by
    rw [lowDigit_map hD,map_sub,←lowDigit_map hD,←lowDigit_map hD]
    exact sub_ne_zero.mpr ne
  have nd : ¬ 5 ∣ (i-j).val := fun h => dif ((ZMod.natCast_eq_zero_iff _ 5).mpr h)
  have co := (Nat.prime_five.coprime_iff_not_dvd.mpr nd).symm.pow_right D
  exact ⟨ZMod.unitOfCoprime (i-j).val co,by rw [ZMod.coe_unitOfCoprime,ZMod.natCast_zmod_val]⟩

theorem flat_of_period {f : Block D → ℝ} (u : (Block D)ˣ)
    (h : ∀ z, f (z+(u : Block D))=f z) (y : Block D) : f y=f 0 := by
  have aux (n : ℕ) : f ((n : Block D)*(u : Block D))=f 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ,add_mul,one_mul,h,ih]
  have e := aux (y*(u⁻¹ : (Block D)ˣ)).val
  rw [ZMod.natCast_zmod_val,mul_assoc,Units.inv_mul,mul_one] at e
  exact e

/-- Zero loss and a nonconstant first digit force the sum block uniform.
No limit, independence approximation, or stationarity is used here. -/
theorem zero_loss_uniform (hD : 1 ≤ D) {p : Block D → Block D → ℝ} (hp : Joint p)
    {c : Block D} (hd : 0 < entropy (digit p)) (h : loss p c=0) :
    distUnif (col (shift p c))=0 := by
  obtain ⟨i,j,hi,hj,ne⟩ := split_fibers hp.prob_row lowDigit hd
  obtain ⟨u,hu⟩ := lowDigit_unit hD ne
  let f := col (shift p c)
  have const (y : Block D) : f y=f 0 := by
    apply flat_of_period u _ y
    rw [hu]
    exact loss_zero_period hp h hi hj
  have total : ∑ z, f z=1 := (hp.shift c).prob_col.2
  have eq : (Fintype.card (Block D) : ℝ) * f 0 = 1 := by
    calc
      _ = ∑ _z : Block D, f 0 := by rw [sum_const,card_univ,nsmul_eq_mul]
      _ = ∑ z, f z := sum_congr rfl (fun z _ => (const z).symm)
      _ = 1 := total
  have eq' : f 0=(Fintype.card (Block D) : ℝ)⁻¹ := by
    rw [←one_div,eq_div_iff (by positivity),mul_comm]
    exact eq
  change distUnif f=0
  apply sum_eq_zero
  intro z _
  rw [const z,eq',sub_self,abs_zero]

section Compact

/-- Continuity holds everywhere, including cells of zero mass. -/
theorem continuous_entropy : Continuous (entropy : (α → ℝ) → ℝ) := by
  unfold entropy
  fun_prop

theorem continuous_dist : Continuous (distUnif : (α → ℝ) → ℝ) := by
  unfold distUnif
  fun_prop

theorem continuous_mutInfo : Continuous (mutInfo : (α → β → ℝ) → ℝ) := by
  unfold mutInfo entropy jointEntropy row col
  fun_prop

theorem continuous_loss (c : Block D) :
    Continuous (fun p : Block D → Block D → ℝ => loss p c) :=
  continuous_mutInfo.add (continuous_mutInfo.comp (show Continuous
    (fun p : Block D → Block D → ℝ => shift p c) from by unfold shift; fun_prop))

theorem continuous_digit :
    Continuous (fun p : Block D → Block D → ℝ => entropy (digit p)) := by
  apply continuous_entropy.comp
  apply continuous_pi
  intro b
  unfold digit push
  apply continuous_finset_sum
  intro x _
  by_cases h : lowDigit x=b
  · simp only [h, if_true]; unfold row; fun_prop
  · simp only [h,if_false]; exact continuous_const

theorem continuous_output (c : Block D) :
    Continuous (fun p : Block D → Block D → ℝ => distUnif (col (shift p c))) := by
  apply continuous_dist.comp
  unfold col shift
  fun_prop

theorem joint_compact : IsCompact {p : α → β → ℝ | Joint p} := by
  have e : {p : α → β → ℝ | Joint p} =
      Set.Icc 0 1 ∩ {p | (∑ i, row p i) = 1} := by
    ext p
    constructor
    · intro hp
      change Joint p at hp
      exact ⟨⟨hp.1,fun i j => (hp.le_row i j).trans (hp.prob_row.le_one i)⟩,hp.2⟩
    · rintro ⟨⟨hn,_⟩,ht⟩
      exact ⟨hn,ht⟩
  rw [e]
  exact isCompact_Icc.inter_right (isClosed_eq (by unfold row; fun_prop) continuous_const)

/-- Every bad block with first-digit entropy at least a has a positive
uniform cost in loss. The modulus D, a and ε are fixed first. -/
theorem local_gap_at_carry (hD : 1 ≤ D) {a ε : ℝ} (ha : 0 < a) (he : 0 < ε)
    (c : Block D) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p : Block D → Block D → ℝ, Joint p →
      a ≤ entropy (digit p) → ε ≤ distUnif (col (shift p c)) → δ ≤ loss p c := by
  let S := {p : Block D → Block D → ℝ | Joint p} ∩
           {p | a ≤ entropy (digit p)} ∩
           {p | ε ≤ distUnif (col (shift p c))}
  have comp : IsCompact S :=
    (joint_compact.inter_right (isClosed_le continuous_const continuous_digit)).inter_right
      (isClosed_le continuous_const (continuous_output c))
  by_cases h : S.Nonempty
  · obtain ⟨p,hp,hmin⟩ := comp.exists_isMinOn h (continuous_loss c).continuousOn
    obtain ⟨⟨hp,hd⟩,bad⟩ := hp
    change Joint p at hp
    change ε ≤ distUnif (col (shift p c)) at bad
    have pos : 0 < loss p c := by
      refine lt_of_le_of_ne (loss_nonneg hp c) ?_
      intro e
      have z := zero_loss_uniform hD hp (ha.trans_le hd) e.symm
      exact he.not_ge (bad.trans z.le)
    exact ⟨loss p c,pos,fun q hq f g => hmin ⟨⟨hq,f⟩,g⟩⟩
  · exact ⟨1,one_pos,fun p hp f g => False.elim (h ⟨p,⟨hp,f⟩,g⟩)⟩

theorem local_gap (hD : 1 ≤ D) {a ε : ℝ} (ha : 0 < a) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (p : Block D → Block D → ℝ) (c : Block D), Joint p →
      a ≤ entropy (digit p) → ε ≤ distUnif (col (shift p c)) → δ ≤ loss p c := by
  choose f pos lower using local_gap_at_carry hD ha he
  obtain ⟨c,_,minc⟩ := exists_min_image (univ : Finset (Block D)) f univ_nonempty
  exact ⟨f c,pos c,fun p d hp hd bad => (minc d (mem_univ _)).trans (lower d p hp hd bad)⟩

end Compact

/-- The weights may include both the position and a conditional history.
This is the fraction of nearly uniform blocks, measured in L¹ (twice TV). -/
def flatMass (μ : Ω → ℝ) (p : Ω → Block D → Block D → ℝ)
    (c : Ω → Block D) (ε : ℝ) : ℝ :=
  ∑ i, μ i * (if distUnif (col (shift (p i) (c i))) < ε then 1 else 0)

universe u

/-- Finite, quantifier-explicit local form of the entropy observation.
The loss tolerance may depend on D; κ/(8·log 5) does not. -/
theorem good_fraction (hD : 1 ≤ D) {κ ε : ℝ} (hk : 0 < κ) (he : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧
      ∀ {ι : Type u} [Fintype ι] (μ : ι → ℝ) (p : ι → Block D → Block D → ℝ) (c : ι → Block D),
      Prob μ → (∀ i, Joint (p i)) →
      κ/2 ≤ ∑ i, μ i * entropy (digit (p i)) →
      (∑ i, μ i * loss (p i) (c i)) ≤ η →
      κ/(8*log 5) ≤ flatMass μ p c ε := by
  have lg : 0 < log 5 := log_pos (by norm_num)
  obtain ⟨δ,hd,gap⟩ := local_gap hD (show 0 < κ/4 by positivity) he
  refine ⟨κ/8/(log 5/δ),by positivity,?_⟩
  intro ι inst μ p c hμ laws high small
  let g : ι → ℝ := fun i =>
    if distUnif (col (shift (p i) (c i))) < ε then 1 else 0
  have per (i : ι) : entropy (digit (p i)) ≤
      κ/4 + g i * log 5 + loss (p i) (c i) * (log 5/δ) := by
    have hn := mul_nonneg (loss_nonneg (laws i) (c i)) (show 0 ≤ log 5/δ by positivity)
    have hu := digit_le (laws i)
    unfold g
    split
    · linarith
    · rename_i hbad
      by_cases h : κ/4 ≤ entropy (digit (p i))
      · have l := gap (p i) (c i) (laws i) h (le_of_not_gt hbad)
        have ll := mul_le_mul_of_nonneg_right l (show 0 ≤ log 5/δ by positivity)
        rw [mul_div_cancel₀ _ hd.ne'] at ll
        linarith
      · linarith
  have b : (∑ i, μ i * entropy (digit (p i))) ≤
      κ/4 + flatMass μ p c ε * log 5 + (∑ i, μ i * loss (p i) (c i)) * (log 5/δ) := by
    calc
      _ ≤ ∑ i, μ i * (κ/4 + g i * log 5 + loss (p i) (c i) * (log 5/δ)) :=
        sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (per i) (hμ.1 i)
      _ = _ := by
        simp only [mul_add,sum_add_distrib,←mul_assoc,←sum_mul,hμ.2,one_mul]
        rfl
  have f := (le_div_iff₀ (by positivity : 0 < log 5/δ)).mp small
  apply (div_le_iff₀ (by positivity : 0 < 8*log 5)).mpr
  linarith

end FiveEntropy
end
