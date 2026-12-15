import ExtremeStopping.Classes.UnitPower
import ExtremeStopping.Intervals.Segment
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.LinearCombination

/-! Route calculus: concatenation retains the actual integer parity constraints. -/

namespace Extreme.Classes

lemma coprime_two_three : IsCoprime (2:ℤ) 3 :=
  ⟨-1,1,by decide⟩

lemma solve_linear {m a : ℤ} (ha : IsCoprime a m) (b : ℤ) :
    ∃ t : ℤ, a*t ≡ b [ZMOD m] := by
  obtain ⟨u,v,hu⟩ := ha
  exact ⟨u*b, Int.modEq_iff_dvd.mpr ⟨v*b, by linear_combination -b*hu⟩⟩

/-- The offset is uniformly bounded and every integral start ending at a
positive integer actually follows the indicated number of forward steps. -/
structure Route (s d : ℕ) (b : ℤ) : Prop where
  bounds : 0 ≤ b ∧ b ≤ 3^d*(2^s-1)
  go : ∀ x y : ℤ, 0 < y → (2:ℤ)^s*y = 3^d*x+b → 0 < x ∧ T^[s] x.toNat = y.toNat

lemma even_route (s : ℕ) : Route s 0 0 := by
  refine ⟨⟨le_rfl,?_⟩,?_⟩
  · simpa using (show 1 ≤ (2:ℤ)^s from one_le_pow₀ (by decide))
  intro x y hy h
  simp only [pow_zero,one_mul,add_zero] at h
  rw [← h]
  refine ⟨by positivity,?_⟩
  have he : ((2:ℤ)^s*y).toNat = 2^s*y.toNat := by
    apply Int.ofNat_inj.mp
    rw [Int.toNat_of_nonneg (by positivity)]
    push_cast
    rw [Int.toNat_of_nonneg hy.le]
  rw [he]
  simpa using even_run y.toNat s 0

lemma odd_route : Route 1 1 1 := by
  refine ⟨by decide,?_⟩
  intro x y hy h
  simp only [pow_one] at h
  refine ⟨by omega,?_⟩
  rw [Function.iterate_one,T,if_neg (by omega)]
  omega

theorem Route.then_do {s u d r : ℕ} {b c : ℤ} (p : Route s d b) (q : Route u r c) :
    Route (s+u) (d+r) (3^r*b + 2^s*c) := by
  obtain ⟨hb,hb'⟩ := p.bounds
  obtain ⟨hc,hc'⟩ := q.bounds
  refine ⟨⟨by positivity,?_⟩,?_⟩
  · rw [pow_add,pow_add]
    have hd : (1:ℤ) ≤ 3^d := one_le_pow₀ (by decide)
    have hu : (1:ℤ) ≤ 2^u := one_le_pow₀ (by decide)
    have h3 : 3^r*(2^u-1) ≤ (3:ℤ)^d*(3^r*(2^u-1)) :=
      le_mul_of_one_le_left (mul_nonneg (by positivity) (sub_nonneg.mpr hu)) hd
    linarith only [mul_le_mul_of_nonneg_left hb' (by positivity : (0:ℤ) ≤ 3^r),
      mul_le_mul_of_nonneg_left (hc'.trans h3) (by positivity : (0:ℤ) ≤ 2^s)]
  intro x y hy h
  rw [pow_add,pow_add] at h
  have he : (2:ℤ)^s * (2^u*y-c) = 3^r * (3^d*x+b) := by linear_combination h
  have hd : (2:ℤ)^s ∣ 3^r * (3^d*x+b) := ⟨_,he.symm⟩
  obtain ⟨z,hz⟩ := IsCoprime.dvd_of_dvd_mul_left coprime_two_three.pow hd
  rw [hz,mul_left_comm] at he
  have hw := mul_left_cancel₀ (by positivity : (2:ℤ)^s ≠ 0) he
  obtain ⟨hz',hr⟩ := q.go z y hy (sub_eq_iff_eq_add.mp hw)
  obtain ⟨hx,ht⟩ := p.go x z hz' hz.symm
  refine ⟨hx,?_⟩
  rw [Nat.add_comm,Function.iterate_add_apply,ht,hr]

lemma one_gap {s : ℕ} (hs : 0 < s) : Route s 1 1 := by
  have h := odd_route.then_do (even_route (s-1))
  rw [Nat.add_sub_of_le hs] at h
  simpa using h

lemma two_gaps {s j : ℕ} (hj : 0 < j) (hs : j < s) : Route s 2 (3+2^j) := by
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
    (h : (2:ℤ)^s*y ≡ 3^d*c+b [ZMOD 3^d*m]) :
    ∃ x b : ℤ, x ≡ c [ZMOD m] ∧ Route s d b ∧ 2^s*y = 3^d*x+b := by
  obtain ⟨t,ht⟩ := h.symm.dvd
  refine ⟨c+m*t,b,Int.modEq_add_modulus_mul_iff.mpr Int.ModEq.rfl |>.symm,p,?_⟩
  linear_combination ht

end Extreme.Classes
