import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Exact-size trimming without increasing the mean
No nonnegativity assumption on the cost function is needed.
-/

namespace Extreme

/-- Discard a maximizer until the requested cardinality remains. -/
theorem trim_mean {α : Type} (A : Finset α) (f : α → ℝ) {q : ℕ}
    (hq : 0 < q) (hle : q ≤ A.card) :
    ∃ F : Finset α, F ⊆ A ∧ F.card = q ∧
      (A.card : ℝ) * (∑ i ∈ F, f i) ≤ q * (∑ i ∈ A, f i) := by
  classical
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    rcases eq_or_lt_of_le hle with he|hlt
    · exact ⟨A, Finset.Subset.refl _, he.symm, by rw [he]⟩
    obtain ⟨x,hx,hmax⟩ := A.exists_max_image f (Finset.card_pos.mp (hq.trans hlt))
    have hrem : q ≤ (A.erase x).card := by rw [Finset.card_erase_of_mem hx]; omega
    obtain ⟨F,hF,hcard,hmean⟩ := ih (A.erase x) (Finset.erase_ssubset hx) hrem
    have hFA : F ⊆ A := hF.trans (Finset.erase_subset _ _)
    have hlast : ∑ i ∈ F, f i ≤ (q : ℝ) * f x := by
      calc
        _ ≤ ∑ _i ∈ F, f x := Finset.sum_le_sum fun i hi => hmax i (hFA hi)
        _ = _ := by rw [Finset.sum_const, hcard, nsmul_eq_mul]
    have hsize : (A.card : ℝ) = ((A.erase x).card : ℝ) + 1 := by
      have : A.card = (A.erase x).card + 1 := by rw [Finset.card_erase_of_mem hx]; omega
      exact_mod_cast this
    refine ⟨F,hFA,hcard,?_⟩
    rw [hsize, add_mul, one_mul, ← Finset.sum_erase_add _ f hx, mul_add]
    exact add_le_add hmean hlast

/-- Choose a minimum-sum q-subset once. The same choice beats the mean
of every larger or equal subfamily, including sets with ties. -/
theorem best_mean {α : Type} (A : Finset α) (f : α → ℝ) {q : ℕ}
    (hq : 0 < q) (hle : q ≤ A.card) :
    ∃ F : Finset α, F ⊆ A ∧ F.card = q ∧ ∀ B : Finset α, B ⊆ A → q ≤ B.card →
      (B.card : ℝ) * (∑ i ∈ F, f i) ≤ q * (∑ i ∈ B, f i) := by
  obtain ⟨F,hF,hmin⟩ := (A.powersetCard q).exists_min_image
    (fun U => ∑ i ∈ U, f i) (Finset.powersetCard_nonempty.mpr hle)
  obtain ⟨hFA,hcard⟩ := Finset.mem_powersetCard.mp hF
  refine ⟨F,hFA,hcard,?_⟩
  intro B hBA hB
  obtain ⟨U,hUB,hU,hmean⟩ := trim_mean B f hq hB
  have h := hmin U (Finset.mem_powersetCard.mpr ⟨hUB.trans hBA,hU⟩)
  exact (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg B.card)).trans hmean

end Extreme
