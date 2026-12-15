import FiveTree.Tree.OddBridge
import FiveTree.Tree.First

/-! First hits in every arithmetic progression, at a cost independent of depth and root. -/

namespace Five
open Finset
open scoped Classical
noncomputable section

lemma Bridge.prepend {m : ℤ} {k : ℕ} (h : Bridge (5*m) k) : Bridge (2*m) (k+1) := by
  intro y hy c
  obtain ⟨w,hw,ht⟩ := h y hy (T c)
  obtain ⟨a,ha⟩ := hw.symm.dvd
  by_cases he : c%2 = 0
  · refine ⟨c+2*m*(5*a),(Int.modEq_add_modulus_mul_iff.mpr Int.ModEq.rfl).symm,?_⟩
    have heq : c+2*m*(5*a) = 2*w := by linear_combination T_even he - 2*ha
    rw [heq,Function.iterate_succ_apply,T_double,ht]
  · refine ⟨c+2*m*a,(Int.modEq_add_modulus_mul_iff.mpr Int.ModEq.rfl).symm,?_⟩
    have hp : (c+2*m*a)%2 ≠ 0 := by rw [mul_assoc]; omega
    have heq : T (c+2*m*a) = w := by
      have ho := T_odd he
      have hi := T_odd hp
      apply mul_left_cancel₀ (by decide : (2:ℤ) ≠ 0)
      linear_combination hi-ho-2*ha
    rw [Function.iterate_succ_apply,heq,ht]

private theorem all_bridge {q : ℕ} (hq : 0 < q) (l : ℕ) :
    ∃ k : ℕ, Bridge (5^l*q) k := by
  induction q using Nat.strong_induction_on generalizing l with
  | h q ih =>
    by_cases h₂ : 2 ∣ q
    · obtain ⟨a,rfl⟩ := h₂
      obtain ⟨k,hk⟩ := ih a (by omega) (by omega) (l+1)
      rw [pow_succ',mul_assoc] at hk
      push_cast
      rw [mul_left_comm]
      exact ⟨_,hk.prepend⟩
    by_cases h₅ : 5 ∣ q
    · obtain ⟨a,rfl⟩ := h₅
      push_cast
      rw [← mul_assoc,← pow_succ]
      exact ih a (by omega) (by omega) (l+1)
    exact odd_bridge hq (Nat.prime_two.coprime_iff_not_dvd.mpr h₂)
      (Nat.prime_five.coprime_iff_not_dvd.mpr h₅) l

/-- Exact-time reachability from every class, simultaneously for every unit root. -/
theorem fixed_bridge {q : ℕ} (hq : 0 < q) : ∃ k : ℕ, Bridge q k := by
  simpa using all_bridge hq 0

def firstResidue (z : ℤ) (n : ℕ) (q c : ℤ) :=
  (leaves z n).filter fun x => x ≡ c [ZMOD q] ∧ ∀ j < n, T^[j] x ≠ z

@[simp] lemma mem_firstResidue {z x q c : ℤ} {n : ℕ} :
    x ∈ firstResidue z n q c ↔
      T^[n] x = z ∧ x ≡ c [ZMOD q] ∧ ∀ j < n, T^[j] x ≠ z := by
  simp [firstResidue]

lemma Bridge.transfer {q : ℤ} {k : ℕ} (h : Bridge q k) (z c : ℤ) (n : ℕ) :
    (firstAt z n).card ≤ (firstResidue z (n+k) q c).card+(k+1) := by
  let bad := (range (k+1)).image fun j => T^[j] z
  have hb : bad.card ≤ k+1 := card_image_le.trans (by simp)
  have sub : firstAt z n ⊆
      (firstResidue z (n+k) q c).image T^[k] ∪ bad := by
    intro y hy
    obtain ⟨hit,h5,hfirst⟩ := mem_firstAt.mp hy
    rw [mem_union]
    by_cases ht : y ∈ bad
    · exact Or.inr ht
    obtain ⟨x,hx,he⟩ := h y h5 c
    refine Or.inl (mem_image.mpr ⟨x,mem_firstResidue.mpr
        ⟨by rw [Function.iterate_add_apply,he,hit],hx,?_⟩,he⟩)
    intro j hj h0
    by_cases hjk : j < k
    · apply ht
      refine mem_image.mpr ⟨k-j,mem_range.mpr (by omega),?_⟩
      rw [← h0,← Function.iterate_add_apply,Nat.sub_add_cancel hjk.le,he]
    · apply hfirst (j-k) (by omega)
      rw [← he,← Function.iterate_add_apply,Nat.sub_add_cancel (by omega),h0]
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add card_image_le hb))

theorem Bridge.bound {q : ℤ} {k : ℕ} (h : Bridge q k) {z : ℤ} (hz : ¬5 ∣ z)
    (c : ℤ) (n : ℕ) :
    (leaves z n).card ≤ (n+1)^2*((firstResidue z (n+k) q c).card+n+k+1) := by
  have := h.transfer z c n
  exact (full_vs_first hz n).trans (Nat.mul_le_mul_left _ (by omega))

end
end Five
