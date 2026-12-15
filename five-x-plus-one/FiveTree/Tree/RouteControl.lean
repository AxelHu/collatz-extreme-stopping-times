import FiveTree.Tree.Route
import Mathlib.FieldTheory.Finite.Basic

/-! A pair of equal-length, equal-weight routes generating one unit of translation. -/

namespace Five
open Finset
open scoped Classical
noncomputable section

lemma common_period {q : ℕ} (hq : 0 < q) (h₂ : Nat.Coprime 2 q) (h₅ : Nat.Coprime 5 q) :
    ∃ h : ℕ, 2 ≤ h ∧ (2:ℤ)^h ≡ 1 [ZMOD q] ∧ (5:ℤ)^h ≡ 1 [ZMOD q] := by
  have h := Nat.totient_pos.mpr hq
  refine ⟨q.totient*2, by omega, ?_, ?_⟩
  · have hh := Int.natCast_modEq_iff.mpr (Nat.ModEq.pow_totient h₂)
    push_cast at hh
    simpa only [pow_mul,one_pow] using hh.pow 2
  · have hh := Int.natCast_modEq_iff.mpr (Nat.ModEq.pow_totient h₅)
    push_cast at hh
    simpa only [pow_mul,one_pow] using hh.pow 2

private lemma two_choices {q h : ℕ} (hh : 2 ≤ h) (h₂ : (2:ℤ)^h ≡ 1 [ZMOD q]) :
    ∃ b c : ℤ, Route (h+h) h b ∧ Route (h+h) h c ∧ c ≡ b+1 [ZMOD q] := by
  obtain ⟨w,hw⟩ := fixed_route (h-1)
  have p := hw.then_do (even_route 1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ h)] at p
  simp only [pow_zero,one_mul,mul_zero,add_zero] at p
  have q' : Route h 1 2 := by
    have t := (even_route 1).then_do (one_gap (by omega : 0 < h-1))
    rw [Nat.add_sub_of_le (by omega : 1 ≤ h)] at t
    simpa using t
  have pa := p.then_do (one_gap (by omega : 0 < h))
  have pb := p.then_do q'
  rw [Nat.sub_add_cancel (by omega : 1 ≤ h)] at pa pb
  refine ⟨_,_,pa,pb,?_⟩
  convert h₂.add_left (5^1*w + 2^h*1) using 1
  ring

private lemma repeat_choices {q h : ℕ} {b c : ℤ} (hb : Route (h+h) h b)
    (hc : Route (h+h) h c) (hbc : c ≡ b+1 [ZMOD q])
    (h₂ : (2:ℤ)^h ≡ 1 [ZMOD q]) (h₅ : (5:ℤ)^h ≡ 1 [ZMOD q])
    (n i : ℕ) (hi : i ≤ n) :
    ∃ w : ℤ, Route ((h+h)*n) (h*n) w ∧ w ≡ n*b+i [ZMOD q] := by
  induction n generalizing i with
  | zero =>
    have : i = 0 := by omega
    exact ⟨0,by simpa using even_route 0,by simp [this]⟩
  | succ n ih =>
    have h2 : (2:ℤ)^((h+h)*n) ≡ 1 [ZMOD q] := by
      simpa only [pow_mul,pow_add,one_mul,one_pow] using (h₂.mul h₂).pow n
    rw [Nat.mul_succ,Nat.mul_succ]
    by_cases hii : i ≤ n
    · obtain ⟨w,hw,hr⟩ := ih i hii
      refine ⟨_,hw.then_do hb,?_⟩
      convert (h₅.mul hr).add (h2.mul_right b) using 1
      push_cast
      ring
    · obtain ⟨w,hw,hr⟩ := ih n le_rfl
      refine ⟨_,hw.then_do hc,?_⟩
      rw [show i=n+1 by omega]
      convert (h₅.mul hr).add (h2.mul hbc) using 1
      push_cast
      ring

/-- The offset can be chosen freely modulo q without changing its low h base-five
digits. The two route parameters s and d are fixed before specifying the target. -/
theorem route_control {q h : ℕ} (hq : 0 < q) (hh : 2 ≤ h)
    (h₂ : (2:ℤ)^h ≡ 1 [ZMOD q]) (h₅ : (5:ℤ)^h ≡ 1 [ZMOD q]) :
    ∃ s d : ℕ, h ≤ d ∧ ∃ b : ℤ, ∀ a : ℤ, ∃ w : ℤ,
      Route s d w ∧ w ≡ a [ZMOD q] ∧ w ≡ b [ZMOD 5^h] := by
  obtain ⟨b,c,hb,hc,hbc⟩ := two_choices hh h₂
  obtain ⟨v,hv⟩ := fixed_route h
  let V : ℤ := 2^((h+h)*q)*v
  refine ⟨(h+h)*q+h,h*q+h,by omega,V,?_⟩
  intro a
  let z := a-V-q*b
  let i := (z % q).toNat
  have hi : i < q :=
    (Int.toNat_lt (Int.emod_nonneg _ (by positivity))).mpr (Int.emod_lt_of_pos _ (by positivity))
  have hh' : (i:ℤ) ≡ z [ZMOD q] := by
    unfold i
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))]
    exact Int.mod_modEq _ _
  obtain ⟨w,hw,hr⟩ := repeat_choices hb hc hbc h₂ h₅ q i hi.le
  refine ⟨_,hw.then_do hv,?_,?_⟩
  · convert (h₅.mul (hr.trans (hh'.add_left (q*b)))).add_right V using 1
    unfold z
    ring
  · rw [add_comm]
    exact (Int.modEq_add_modulus_mul_iff.mpr Int.ModEq.rfl).symm

end
end Five
