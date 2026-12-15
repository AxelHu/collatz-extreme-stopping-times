import ExtremeStopping.Classes.OddBridge

/-! A fixed-time entrance from every class, with a fixed rescaling for each class. -/

namespace Extreme.Classes

lemma Bridge.prepend {m : ℤ} {k : ℕ} (h : Bridge (3*m) k) : Bridge (2*m) (k+1) := by
  intro c
  obtain ⟨e,a,t,hr,ht,hd⟩ : ∃ (e : ℕ) (a t : ℤ),
      Route 1 e a ∧ 2*t = 3^e*c+a ∧ (3:ℤ)^e ∣ 3 := by
    by_cases he : c%2 = 0
    · exact ⟨0,0,c/2,even_route 1,by simp; omega,by decide⟩
    · exact ⟨1,1,(3*c+1)/2,odd_route,by simp; omega,by decide⟩
  obtain ⟨d,h⟩ := h t
  refine ⟨e+d,?_⟩
  intro y hy
  obtain ⟨w,b,hw,p,hp⟩ := h y hy
  obtain ⟨j,hj⟩ := hw.symm.dvd
  obtain ⟨l,hl⟩ := hd
  rw [Nat.add_comm k]
  refine ⟨c+2*m*(l*j),_,(Int.modEq_add_modulus_mul_iff.mpr Int.ModEq.rfl).symm,
    hr.then_do p,?_⟩
  rw [pow_add (2:ℤ),pow_add (3:ℤ),pow_one]
  linear_combination 2*hp + 2*3^d*hj + 3^d*ht + 2*3^d*m*j*hl

private theorem all_bridge {q : ℕ} (hq : 0 < q) (l : ℕ) :
    ∃ k : ℕ, Bridge (3^l*q) k := by
  induction q using Nat.strong_induction_on generalizing l with
  | h q ih =>
    by_cases h₂ : 2 ∣ q
    · obtain ⟨a,rfl⟩ := h₂
      obtain ⟨k,hk⟩ := ih a (by omega) (by omega) (l+1)
      rw [pow_succ',mul_assoc] at hk
      push_cast
      rw [mul_left_comm]
      exact ⟨_,hk.prepend⟩
    by_cases h₃ : 3 ∣ q
    · obtain ⟨a,rfl⟩ := h₃
      push_cast
      rw [← mul_assoc,← pow_succ]
      exact ih a (by omega) (by omega) (l+1)
    exact odd_bridge hq (Nat.prime_two.coprime_iff_not_dvd.mpr h₂)
      (Nat.prime_three.coprime_iff_not_dvd.mpr h₃) l

/-- Exact-time reachability from every class, simultaneously for every unit root. -/
theorem fixed_bridge {q : ℕ} (hq : 0 < q) : ∃ k : ℕ, Bridge q k := by
  simpa using all_bridge hq 0

/-- The exponent d in the height bound is chosen before the unit target y. -/
theorem entrance {q : ℕ} (hq : 0 < q) :
    ∃ k : ℕ, ∀ c : ℕ, ∃ d : ℕ, ∀ y : ℕ, ¬3 ∣ y → ∃ x : ℕ,
      0 < x ∧ x ≡ c [MOD q] ∧ T^[k] x = y ∧
      3^d*x ≤ 2^k*y ∧ 2^k*y ≤ 3^d*x + 3^d*2^k := by
  obtain ⟨k,hk⟩ := fixed_bridge hq
  refine ⟨k,?_⟩
  intro c
  obtain ⟨d,hd⟩ := hk c
  refine ⟨d,?_⟩
  intro y hy
  have hy' : ¬(3:ℤ) ∣ y := by exact_mod_cast hy
  obtain ⟨x,b,hx,r,he⟩ := hd y hy'
  have hypos : 0 < (y:ℤ) := by omega
  obtain ⟨hxpos,ht⟩ := r.go x y hypos he
  obtain ⟨hb,hb'⟩ := r.bounds
  refine ⟨x.toNat,by omega,?_,by simpa using ht,?_,?_⟩
  · rw [← Int.natCast_modEq_iff,Int.toNat_of_nonneg hxpos.le]
    exact hx
  · have hh : 3^d*(x.toNat:ℤ) ≤ 2^k*y := by
      rw [Int.toNat_of_nonneg hxpos.le,he]
      exact le_add_of_nonneg_right hb
    exact_mod_cast hh
  · have hh : 2^k*(y:ℤ) ≤ 3^d*(x.toNat:ℤ)+3^d*2^k := by
      rw [Int.toNat_of_nonneg hxpos.le,he]
      exact add_le_add le_rfl (hb'.trans (mul_le_mul_of_nonneg_left
        (sub_le_self _ (by decide)) (by positivity)))
    exact_mod_cast hh

end Extreme.Classes
