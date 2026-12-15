import FiveTree.Tree.UnitPower
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.LinearCombination

/-! Route calculus: concatenation retains the actual integer parity constraints. -/

namespace Five
open Finset
open scoped Classical
noncomputable section

lemma coprime_two_five : IsCoprime (2:ℤ) 5 :=
  ⟨-2,1,by decide⟩

lemma solve_linear {m a : ℤ} (ha : IsCoprime a m) (b : ℤ) :
    ∃ t : ℤ, a*t ≡ b [ZMOD m] := by
  obtain ⟨u,v,hu⟩ := ha
  exact ⟨u*b, Int.modEq_iff_dvd.mpr ⟨v*b, by linear_combination -b*hu⟩⟩

/-- An integral solution of the displayed equation must follow the indicated
number of actual forward steps. We need no choice of a parity at the endpoint. -/
def Route (s d : ℕ) (b : ℤ) : Prop :=
  ∀ x y : ℤ, (2:ℤ)^s*y = 5^d*x+b → T^[s] x = y

lemma even_route (s : ℕ) : Route s 0 0 := by
  intro x y h
  simp only [pow_zero,one_mul,add_zero] at h
  rw [← h,T_pad]

lemma odd_route : Route 1 1 1 := by
  intro x y h
  simp only [pow_one] at h
  rw [Function.iterate_one]
  have he : x%2 ≠ 0 := by omega
  have ho := T_odd he
  omega

theorem Route.then_do {s u d r : ℕ} {b c : ℤ} (p : Route s d b) (q : Route u r c) :
    Route (s+u) (d+r) (5^r*b + 2^s*c) := by
  intro x y h
  rw [pow_add,pow_add] at h
  have he : (2:ℤ)^s * (2^u*y-c) = 5^r * (5^d*x+b) := by linear_combination h
  have hd : (2:ℤ)^s ∣ 5^r * (5^d*x+b) := ⟨_,he.symm⟩
  obtain ⟨z,hz⟩ := (IsCoprime.dvd_of_dvd_mul_left coprime_two_five.pow hd)
  rw [hz,mul_left_comm] at he
  have hw := mul_left_cancel₀ (by positivity : (2:ℤ)^s ≠ 0) he
  rw [Nat.add_comm,Function.iterate_add_apply,p x z hz.symm,q z y (sub_eq_iff_eq_add.mp hw)]

lemma one_gap {s : ℕ} (hs : 0 < s) : Route s 1 1 := by
  have h := odd_route.then_do (even_route (s-1))
  rw [Nat.add_sub_of_le hs] at h
  simpa using h

lemma two_gaps {s j : ℕ} (hj : 0 < j) (hs : j < s) : Route s 2 (5+2^j) := by
  have h := (one_gap hj).then_do (one_gap (Nat.sub_pos_of_lt hs))
  rw [Nat.add_sub_of_le hs.le] at h
  simpa using h

lemma fixed_route (s : ℕ) : ∃ b : ℤ, Route s s b := by
  induction s with
  | zero => exact ⟨0,even_route 0⟩
  | succ s ih =>
    obtain ⟨b,hb⟩ := ih
    exact ⟨_,hb.then_do odd_route⟩

theorem Route.reach {s d : ℕ} {b y c m : ℤ} (p : Route s d b)
    (h : (2:ℤ)^s*y ≡ 5^d*c+b [ZMOD 5^d*m]) :
    ∃ x : ℤ, x ≡ c [ZMOD m] ∧ T^[s] x = y := by
  obtain ⟨t,ht⟩ := h.symm.dvd
  refine ⟨c+m*t, Int.modEq_add_modulus_mul_iff.mpr Int.ModEq.rfl |>.symm, p _ y ?_⟩
  linear_combination ht

end
end Five
