import ExtremeStopping.Entropy.Block

/-! # A cofinal entropy rate for near-extreme input laws -/
set_option autoImplicit false
noncomputable section
namespace CollatzEntropyBlock
open Finset Real

theorem entropy_nonneg {α : Type*} [Fintype α] {p : α → ℝ} (h : Prob p) :
    0 ≤ entropy p := by
  apply sum_nonneg
  intro i _
  rw [negMulLog_def]
  have l := log_nonpos (h.1 i) (h.le_one i)
  nlinarith [mul_nonpos_of_nonneg_of_nonpos (h.1 i) l]

theorem entropy_block_le {n : ℕ} {p : Block n → ℝ} (h : Prob p) :
    entropy p ≤ log 3 * n := by
  have e := entropy_le_log_card h
  rw [ZMod.card,Nat.cast_pow,Nat.cast_ofNat,log_pow,mul_comm] at e
  exact e

/-- A rate is cofinal if it can be met arbitrarily far out with
arbitrarily fine tolerance. P may include restrictions on lengths
or existential quantification over deterministic tables. -/
def cofinalRate (P : ℝ → (n : ℕ) → (Block n → ℝ) → Prop) (r : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n ≥ N, ∃ μ : Block n → ℝ, P ε n μ ∧ r * n ≤ entropy μ

/-- No limiting sequence, all-length existence, optimizing table
selection or uniqueness of near-extremizers is assumed. -/
theorem entropy_rate (P : ℝ → (n : ℕ) → (Block n → ℝ) → Prop)
    (prob : ∀ {ε n μ}, 0 < ε → P ε n μ → Prob μ)
    (mono : ∀ {ε ε' n μ}, 0 < ε → ε ≤ ε' → P ε n μ → P ε' n μ)
    (many : ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n ≥ N, ∃ μ, P ε n μ) :
    ∃ R : ℝ, 0 ≤ R ∧ R ≤ log 3 ∧
      (∀ ξ : ℝ, 0 < ξ → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ N : ℕ, ∀ {ε : ℝ} {n : ℕ} {μ : Block n → ℝ},
        0 < ε → ε ≤ ε₀ → N ≤ n → P ε n μ → entropy μ ≤ (R+ξ)*n) ∧
      (∀ ξ : ℝ, 0 < ξ → ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n ≥ N, ∃ μ,
        P ε n μ ∧ (R-ξ)*n ≤ entropy μ) := by
  let S : Set ℝ := {r | cofinalRate P r}
  have zero : (0 : ℝ) ∈ S := by
    intro ε he N
    obtain ⟨n,hn,μ,hμ⟩ := many ε he N
    exact ⟨n,hn,μ,hμ,by rw [zero_mul]; exact entropy_nonneg (prob he hμ)⟩
  have b (r : ℝ) (hr : r ∈ S) : r ≤ log 3 := by
    obtain ⟨n,hn,μ,hμ,h⟩ := hr 1 one_pos 1
    have pos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n from hn)
    exact (mul_le_mul_iff_left₀ pos).mp (h.trans (entropy_block_le (prob one_pos hμ)))
  have bd : BddAbove S := ⟨log 3,fun r hr => b r hr⟩
  have ne : S.Nonempty := ⟨0,zero⟩
  refine ⟨sSup S,le_csSup bd zero,csSup_le ne b,?_,?_⟩
  · intro ξ hξ
    have bad : ¬ cofinalRate P (sSup S+ξ) :=
      fun h => (lt_add_of_pos_right _ hξ).not_ge (le_csSup bd h)
    unfold cofinalRate at bad
    push Not at bad
    obtain ⟨ε₀,h₀,N,bad⟩ := bad
    exact ⟨ε₀,h₀,N,fun he h hn hμ => (bad _ hn _ (mono he h hμ)).le⟩
  · intro ξ hξ ε he N
    obtain ⟨r,hr,lo⟩ := exists_lt_of_lt_csSup ne (sub_lt_self (sSup S) hξ)
    obtain ⟨n,hn,μ,hμ,h⟩ := hr ε he N
    exact ⟨n,hn,μ,hμ,(mul_le_mul_of_nonneg_right lo.le (Nat.cast_nonneg _)).trans h⟩

end CollatzEntropyBlock
end
