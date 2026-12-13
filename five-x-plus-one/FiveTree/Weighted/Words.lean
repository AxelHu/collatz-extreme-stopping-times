import FiveTree.Inverse.Pack
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# The finite alphabets and their geometric weights

The cutoff applies to each letter separately. All estimates will be
uniform in the cutoff, so there is no interchange of infinite sums.
-/

namespace Five.Tilt
open FiveEntropy Real Finset
open scoped Classical
noncomputable section

def glyph (i : ℕ) : Word := [letter (i+1)]

@[simp] theorem glyph_clk (i : ℕ) : clk (glyph i) = i+1 := by
  simp [glyph,letter_cost (show 1 ≤ i+1 by omega)]

theorem glyph_inj : Function.Injective glyph := by
  intro i j h
  have hh := congrArg clk h
  simpa using hh

def alphabet (k : ℕ) := (range k).image glyph

def words (k : ℕ) : ℕ → Lot
  | 0 => {[]}
  | n+1 => pack (alphabet k) (words k n)

theorem split (k l n : ℕ) : words k (l+n) = pack (words k l) (words k n) := by
  induction l with
  | zero => simp [words]
  | succ l ih => rw [Nat.succ_add,words,ih,words,pack_assoc]

theorem length {k n : ℕ} {w : Word} (h : w ∈ words k n) : w.length = n := by
  induction n generalizing w with
  | zero => rw [mem_singleton.mp h]; rfl
  | succ n ih =>
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_pack.mp h
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    rw [List.length_append,ih hv,show (glyph i).length = 1 from rfl,Nat.add_comm]

theorem included {k : ℕ} (w : Word) (h : clk w ≤ k) : w ∈ words k w.length := by
  induction w with
  | nil => exact mem_singleton_self _
  | cons a w ih =>
    rw [clk_cons] at h
    have hp := cost_pos a
    have he : letter (cost a-1+1) = a := cost_inj (by rw [Nat.sub_add_cancel hp,letter_cost hp])
    have hm : [a] ∈ alphabet k := by
      exact mem_image.mpr ⟨cost a-1,mem_range.mpr (by omega),by rw [glyph,he]⟩
    exact mem_pack.mpr ⟨[a],hm,w,ih (by omega),rfl⟩

def weight (t : ℝ) (w : Word) : ℝ := t^clk w

theorem geometric {t M : ℝ} (ht : 0 < t) (hM : 0 < M) (he : t*(M+1)=M) (k : ℕ) :
    (∑ w ∈ alphabet k, weight t w) ≤ M := by
  rw [alphabet,sum_image glyph_inj.injOn]
  simp only [weight,glyph_clk]
  have h (n : ℕ) : (∑ i ∈ range n, t^(i+1)) + t^n*M = M := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,pow_succ]
      linarith only [ih,congrArg (fun z => t^n*z) he]
  exact le_trans (le_add_of_nonneg_right (by positivity : 0 ≤ t^k*M)) (h k).le

theorem mass {t M : ℝ} (ht : 0 < t) (hM : 0 < M) (he : t*(M+1)=M) (k n : ℕ) :
    (∑ w ∈ words k n, weight t w) ≤ M^n := by
  induction n with
  | zero => simp [words,weight]
  | succ n ih =>
    have hd : ∀ w ∈ alphabet k, w.length = 1 := by
      intro w hw
      obtain ⟨_,_,rfl⟩ := mem_image.mp hw
      rfl
    rw [words,pack,sum_stack hd]
    simp only [weight,clk_append,pow_add,←mul_sum,←sum_mul]
    rw [pow_one,mul_comm (M^n) M]
    exact mul_le_mul (geometric ht hM he k) ih
      (sum_nonneg (fun w _ => pow_nonneg ht.le _)) hM.le

def τ : ℝ := 5/6

theorem pos : 0 < τ := by norm_num [τ]

theorem wt_le_one (w : Word) : weight τ w ≤ 1 :=
  pow_le_one₀ pos.le (by norm_num [τ])

theorem wt_pos (w : Word) : 0 < weight τ w := pow_pos pos _

theorem full_mass (k n : ℕ) : (∑ w ∈ words k n, weight τ w) ≤ 5^n :=
  mass pos (by norm_num) (by norm_num [τ]) k n

/-- A fixed upper clock cutoff on a prefix. The entire omitted mass,
even before imposing legality, is at most one. -/
theorem long_mass {k l : ℕ} {A : Lot} (ha : A ⊆ words k l)
    (hl : ∀ w ∈ A, 64*l ≤ clk w) :
    (∑ w ∈ A, weight τ w) ≤ 1 := by
  have h := mass (by norm_num : (0:ℝ)<11/12) (by norm_num : (0:ℝ)<11) (by norm_num) k l
  have h' : (∑ w ∈ A, weight (11/12) w) ≤ 11^l :=
    (sum_le_sum_of_subset_of_nonneg ha (fun w _ _ => by unfold weight; positivity)).trans h
  calc
    _ ≤ ∑ w ∈ A, (10/11:ℝ)^(64*l)*weight (11/12) w := by
      apply sum_le_sum
      intro w hw
      rw [weight,weight,show τ=10/11*(11/12) by norm_num [τ],mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by norm_num) (by norm_num)
        (hl w hw)) (by positivity)
    _ ≤ (10/11:ℝ)^(64*l)*11^l := by
      rw [←mul_sum]
      exact mul_le_mul_of_nonneg_left h' (by positivity)
    _ ≤ 1 := by rw [pow_mul,←mul_pow]; exact pow_le_one₀ (by positivity) (by norm_num)

end
end Five.Tilt
