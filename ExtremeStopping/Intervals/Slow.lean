import ExtremeStopping.Intervals.Branch

/-!
# Exact times and an integer control on the terminal location

The initial gap is in [s+1,s+6], so the target n need only dominate all
six possibilities. The main term is multiplied by the single factor 2^q
in the one-sided error bound.
-/

namespace Extreme

theorem Branch.integer_supply {B H : ℕ} (h : Branch B H) (hd : 3^B ≤ 2^H)
    (p r s n : ℕ) (hs : 4 ≤ s)
    (ht : p*H+s+6+(6*r+13) ≤ n)
    (hbuf : 1+3*(p*3^B+3^(r+2)) < 2^s) :
    ∃ F : Finset ℕ, F.card = 2^p ∧ ∀ b ∈ F, UnitOdd b ∧ First b 1 n ∧
      3^(p*B+(r+3))*b ≤ 2^n ∧
      2^s*2^n ≤ 2^s*(3^(p*B+(r+3))*b) + 2^n*(1+3*(p*3^B+3^(r+2))) := by
  obtain ⟨q,u,hq,hq',hu,he,hf⟩ := start_high s hs
  have hp : 2^s ≤ 2^q := Nat.pow_le_pow_right (by decide : 0 < 2) hq.le
  have hb : p*3^B+3^(r+2) < u := by omega
  let t := n-(q+p*H)
  obtain ⟨F,hF,hg⟩ := h.fill hd hu (t := t) (by unfold t; omega) hb
  refine ⟨F,hF,?_⟩
  intro b hx
  have h1 := hg _ hx
  have hn : n = q+(p*H+t) := by unfold t; omega
  have hm : p*B+(r+3) = p*B+(r+2)+1 := by omega
  refine ⟨h1.live,⟨?_,?_⟩,?_,?_⟩
  · rw [hn,Function.iterate_add_apply,h1.run,hf.1]
  · intro j hj
    by_cases hlt : j < p*H+t
    · exact h1.avoid _ hlt
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hlt)
    rw [add_comm (p*H+t),Function.iterate_add_apply,h1.run]
    exact hf.2 i (by omega)
  · rw [hm,pow_succ' 3,hn,pow_add 2 q,he]
    have hhi := h1.upper
    nlinarith only [hhi, Nat.zero_le ((2:ℕ)^(p*H+t))]
  · let L := p * 3^B + 3^(r+2)
    let U := 3^(p*B+(r+2)) * b
    let V := 2 ^ (p*H+t)
    have hl : V*u ≤ U + V*L := h1.lower
    have h0 : 2 ^ n ≤ 3*U + V*(1+3*L) := by
      rw [hn,pow_add 2 q,he]
      change (3*u+1)*V ≤ _
      nlinarith only [hl]
    have hp' : 2^s * V ≤ 2^n := by
      rw [hn,pow_add 2 q]
      exact Nat.mul_le_mul_right _ hp
    have h2 := Nat.mul_le_mul_left (2^s) h0
    have h3 := Nat.mul_le_mul_right (1+3*L) hp'
    rw [hm,pow_succ' 3,mul_assoc 3]
    change 2^s*2^n ≤ 2^s*(3*U) + 2^n*(1+3*L)
    nlinarith only [h2,h3]

end Extreme
