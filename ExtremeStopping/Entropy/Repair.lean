import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! # Deterministic correction of one finite block -/
set_option autoImplicit false
noncomputable section
namespace CollatzEntropyBlock
open Finset Real
open scoped Classical

private theorem log_tangent {x : ℝ} (hx : 0 < x) : 1 - x⁻¹ ≤ log x := by
  have h := log_le_sub_one_of_pos (inv_pos.mpr hx)
  rw [log_inv] at h
  linarith

private theorem log_large {x k : ℝ} (hk : 0 < k) (h1 : k ≤ 1) (hx : 1+k ≤ x) :
    1 ≤ (2/k) * log x := by
  have xp : 0 < x := by linarith
  have bound : x⁻¹ ≤ 1-k/2 := by
    rw [inv_le_iff_one_le_mul₀ xp]
    nlinarith [mul_le_mul_of_nonneg_right hx (by linarith : 0 ≤ 1-k/2)]
  rw [div_mul_eq_mul_div,le_div_iff₀ hk]
  linarith [log_tangent xp]

private theorem log_small {x d : ℝ} (hd : d ≤ 1/2) (lo : 1-d ≤ x) (hi : x ≤ 1+d) :
    x-1-2*d^2 ≤ log x := by
  have half : 1/2 ≤ x := by linarith
  have xp : 0 < x := by linarith
  apply le_trans _ (log_tangent xp)
  rw [le_sub_comm,inv_le_iff_one_le_mul₀ xp]
  nlinarith [mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi),
    mul_le_mul_of_nonneg_right half (sq_nonneg d)]

/-- Uniformly over all densities on a fixed finite block alphabet,
a deterministic correction pays at most τ per symbol after deducting
a fixed multiple of the achieved log density. The same multiplier
works for every density. -/
theorem deterministic_repair (α : Type*) [Fintype α] [Nonempty α] [DecidableEq α]
    {τ : ℝ} (ht : 0 < τ) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ f : α → ℝ, (∀ i, 0 ≤ f i) → (∑ i, f i) = Fintype.card α →
      ∃ g : α → α, (∀ i, 0 < f (g i)) ∧
        ∑ i, ((if g i=i then 0 else 1 : ℝ) - L * log (f (g i))) ≤ Fintype.card α * τ := by
  let N : ℝ := Fintype.card α
  have hN : 1 ≤ N := by unfold N; exact_mod_cast (show 1 ≤ Fintype.card α from Fintype.card_pos)
  have hN0 : 0 < N := by linarith
  let k := min (1/(2*N)) (τ/(4*N^2))
  have hk : 0 < k := by unfold k; positivity
  have dk := (le_div_iff₀ (by positivity : 0 < 2*N)).mp
    (show k ≤ 1/(2*N) from min_le_left _ _)
  have tk := (le_div_iff₀ (by positivity : 0 < 4*N^2)).mp
    (show k ≤ τ/(4*N^2) from min_le_right _ _)
  have kn : k ≤ N*k := by simpa using mul_le_mul_of_nonneg_right hN hk.le
  have half : N*k ≤ 1/2 := by linarith
  have one : k ≤ 1 := by linarith
  have L : 0 < 2/k := by positivity
  refine ⟨2/k,by rw [le_div_iff₀ hk]; linarith,?_⟩
  intro f _ mass
  change (∑ i, f i) = N at mass
  by_cases large : ∃ j, 1+k ≤ f j
  · obtain ⟨j,hj⟩ := large
    refine ⟨fun _ => j,fun _ => by linarith,?_⟩
    apply le_trans _ (show (∑ _i : α, τ) ≤ Fintype.card α * τ by
      rw [sum_const,nsmul_eq_mul,card_univ])
    apply sum_le_sum
    intro i _
    have h := log_large hk one hj
    split <;> linarith
  push Not at large
  have low (i : α) : 1-N*k ≤ f i := by
    have h := single_le_sum (s:=univ) (f:=fun j => 1+k-f j)
      (fun j _ => sub_nonneg.mpr (large j).le) (mem_univ i)
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,mass] at h
    change 1+k-f i ≤ N*(1+k)-N at h
    linarith
  have cost : (2/k)*(2*(N*k)^2) ≤ τ := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hk]
    nlinarith [mul_le_mul_of_nonneg_right tk hk.le]
  refine ⟨id,fun i => by simpa using (show 0 < f i by linarith [low i]),?_⟩
  calc
    _ ≤ ∑ i, (τ - (2/k)*(f i-1)) := by
      apply sum_le_sum
      intro i _
      simp only [id_eq,if_true]
      have h := log_small half (low i) (by linarith [large i])
      linarith [mul_le_mul_of_nonneg_left h L.le]
    _ = _ := by
      rw [sum_sub_distrib,←mul_sum,sum_sub_distrib,mass]
      simp [N]

end CollatzEntropyBlock
end
