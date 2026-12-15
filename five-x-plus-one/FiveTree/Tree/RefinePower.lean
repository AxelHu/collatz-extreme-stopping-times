import FiveTree.Tree.Route

/-! Lifting a binary power to a longer 5-adic congruence while preserving another period. -/

namespace Five
open Finset
open scoped Classical
noncomputable section

lemma solve_congr {m a b c : ℤ} (ha : IsCoprime a m) (h : a*b ≡ a*c [ZMOD m]) :
    b ≡ c [ZMOD m] := by
  apply Int.modEq_iff_dvd.mpr
  exact ha.symm.dvd_of_dvd_mul_left (by rw [mul_sub]; exact h.dvd)

lemma two_lift_shift (r s : ℕ) (z : ℤ) (hz : ¬ 5 ∣ z) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 8 * 5^(r+1) ∧
      (2:ℤ)^(s+j) ≡ z [ZMOD 5^(r+2)] := by
  obtain ⟨x,hx⟩ := solve_linear (show IsCoprime ((2:ℤ)^s) (5^(r+2))
      from coprime_two_five.pow) z
  have hx' : ¬5 ∣ x := by
    intro hd
    exact hz ((hx.of_dvd (dvd_pow_self 5 (by omega))).dvd_iff.mp (dvd_mul_of_dvd_right hd _))
  obtain ⟨j,hj,hl,h⟩ := two_lift_int r x hx'
  refine ⟨j,hj,hl,?_⟩
  rw [pow_add (2:ℤ)]
  exact (h.mul_left _).trans hx

private theorem gcd_five_dvd (r h : ℕ) (hh : 0 < h) :
    Nat.gcd (5^r) h ∣ 5^h := by
  obtain ⟨k,_,hk⟩ := (Nat.dvd_prime_pow Nat.prime_five).mp (Nat.gcd_dvd_left (5^r) h)
  have h1 := Nat.gcd_le_right (5^r) hh
  rw [hk] at h1 ⊢
  exact Nat.pow_dvd_pow _ ((Nat.lt_pow_self (by decide : 1 < 5)).le.trans h1)

/-- If an initial exponent is correct modulo 5^(h+1), its further lift may
be chosen in the same residue class modulo 4h. No coprimality of h and 5. -/
theorem refine_power {h r s : ℕ} (hh : 0 < h) (hr : h ≤ r) {z : ℤ}
    (hz : (2:ℤ)^s ≡ z [ZMOD 5^(h+1)]) :
    ∃ k : ℕ, k < 5^r*h ∧ h ∣ k ∧ (2:ℤ)^(s+4*k) ≡ z [ZMOD 5^(r+1)] := by
  obtain ⟨x,hx⟩ := solve_linear (show IsCoprime ((2:ℤ)^s) (5^(r+1))
      from coprime_two_five.pow) z
  have hdiv : (5:ℤ)^(h+1) ∣ 5^(r+1) := pow_dvd_pow _ (by omega)
  have he : x ≡ 1 [ZMOD 5^(h+1)] := by
    apply solve_congr (show IsCoprime ((2:ℤ)^s) (5^(h+1)) from coprime_two_five.pow)
    rw [mul_one]
    exact (hx.of_dvd hdiv).trans hz.symm
  obtain ⟨l,_,hl⟩ := sixteen_lift_int r x (he.of_dvd (dvd_pow_self 5 (by omega)))
  have hw : 5^h ∣ l := by
    apply lift_sixteen.mp
    rw [← Int.natCast_modEq_iff]
    push_cast
    exact (hl.of_dvd hdiv).trans he
  have ok := Nat.modEq_zero_iff_dvd.mpr ((gcd_five_dvd r h hh).trans hw)
  let k := (Nat.chineseRemainder' ok).val
  have hk : k ≡ l [MOD 5^r] := (Nat.chineseRemainder' ok).property.1
  have h0 : h ∣ k := Nat.modEq_zero_iff_dvd.mp (Nat.chineseRemainder' ok).property.2
  have h1 : k < 5^r*h := (Nat.chineseRemainder'_lt_lcm ok (by positivity) hh.ne').trans_le
    (Nat.lcm_le_mul (by positivity) hh)
  have heq : (16:ℤ)^k ≡ 16^l [ZMOD 5^(r+1)] := by
    have hn := Int.natCast_modEq_iff.mpr (lift_distinct.mpr hk)
    push_cast at hn
    exact hn
  refine ⟨k,h1,h0,?_⟩
  rw [pow_add (2:ℤ),pow_mul (2:ℤ),show (2:ℤ)^4=16 by decide]
  exact ((heq.trans hl).mul_left _).trans hx

end
end Five
