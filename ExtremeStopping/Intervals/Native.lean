import ExtremeStopping.Intervals.Segment

namespace Extreme

def ecost (e : Bool) : ℕ := 1 + e.toNat

def Native (w : Word) (e : Bool) (u : ℕ) : Prop :=
  2 ^ (clk w + ecost e) * u ≡ bias w + 3 ^ w.length [MOD 3 ^ (w.length+1)]

theorem ecost_bounds (e : Bool) : 1 ≤ ecost e ∧ ecost e ≤ 2 := by
  cases e <;> decide

theorem Native.unit {w : Word} {e : Bool} {u : ℕ} (h : Native w e u) :
    ¬3 ∣ u := by
  intro hu
  have ht := (Nat.ModEq.of_dvd (dvd_pow_self 3 (by omega)) h).trans (bias_mod w)
  have hd := (ht.dvd_iff (dvd_refl 3)).mp (dvd_mul_of_dvd_right hu _)
  have hc : Nat.Coprime 3 (2 ^ clk w) := Nat.Coprime.pow_right _ (by decide)
  exact (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mp hc hd

theorem Native.cons {a : Letter} {w : Word} {e : Bool} {u : ℕ}
    (h : Native (a :: w) e u) :
    ∃ z : ℕ, 2 ^ (2*a.k+ecost e)*u = 3*z+1 ∧ Native w a.e z := by
  let B := 2 ^ (clk w + tailCost a)
  let g := 2*a.k+ecost e
  have hh : B * (2 ^ g * u) ≡ B + 3 * (bias w + 3 ^ w.length)
      [MOD 3 * 3 ^ (w.length+1)] := by
    unfold Native at h
    rw [List.length_cons, bias_cons, clk_cons, cost,
      show 2*a.k + tailCost a + clk w + ecost e = clk w + tailCost a + g
        by unfold g; omega,
      pow_add 2 (clk w + tailCost a), mul_assoc, pow_succ' 3 (w.length+1),
      pow_succ' 3 w.length, add_assoc (2 ^ _), ← mul_add] at h
    rw [pow_succ' 3 w.length]
    exact h
  have h3 : B * (2 ^ g * u) ≡ B * 1 [MOD 3] := by
    rw [mul_one]
    apply (hh.of_dvd (dvd_mul_right _ _)).trans
    exact Nat.add_modulus_mul_modEq_iff.mpr Nat.ModEq.rfl
  have hb : Nat.Coprime 3 B := Nat.Coprime.pow_right _ (by decide)
  have h1 := Nat.ModEq.cancel_left_of_coprime hb h3
  obtain ⟨z,hz⟩ := (Nat.modEq_iff_exists_eq_add (show 1 ≤ 2 ^ g * u from
    Nat.mul_pos (by positivity) (Nat.pos_of_ne_zero (fun hh => h.unit (by simp [hh]))))).mp h1.symm
  refine ⟨z, hz.trans (Nat.add_comm _ _), ?_⟩
  rw [hz, mul_add B, mul_one, mul_left_comm B 3] at hh
  exact Nat.ModEq.mul_left_cancel' (by decide : 3 ≠ 0) (Nat.ModEq.add_left_cancel' _ hh)

theorem Native.segment {w : Word} {e : Bool} {u : ℕ} (h : Native w e u) (ho : Odd u) :
    ∃ (b t : ℕ) (f : Bool), Segment u b t w.length ∧
       clk w + ecost e = t + ecost f ∧
       2 ^ (clk w + ecost e) * u = bias w + 3 ^ w.length * (2 ^ ecost f * b) := by
  induction w generalizing e u with
  | nil =>
    refine ⟨u,0,e,zeroSegment ⟨ho,h.unit⟩,rfl,?_⟩
    simp
  | cons a w ih =>
    obtain ⟨z,hz,hv⟩ := h.cons
    have p := stepSegment (by have := ecost_bounds e; omega : 0 < 2*a.k+ecost e) hz hv.unit
    obtain ⟨b,t,f,q,ht,he⟩ := ih hv p.live.odd
    refine ⟨b,2*a.k+ecost e+t,f,by simpa [Nat.add_comm 1] using p.append q,?_,?_⟩
    · simp only [clk_cons,cost,tailCost,ecost] at ht ⊢
      omega
    · rw [clk_cons,cost,
        show 2*a.k + tailCost a + clk w + ecost e = clk w + ecost a.e + (2*a.k+ecost e)
          by change 2*a.k + ecost a.e + _ + _ = _; omega,
        pow_add 2 (clk w + ecost a.e), mul_assoc, hz, mul_add, mul_one,
        mul_left_comm (2 ^ _) 3, he, bias_cons, List.length_cons, pow_succ']
      change _ = 2 ^ (clk w + ecost a.e) + 3 * bias w + _
      ring

theorem unit_code {u : ℕ} (hu : ¬ 3 ∣ u) :
    ∃ (e : Bool) (x : ℕ), 2 ^ ecost e * u = 1 + 3*x := by
  rcases (by omega : u % 3 = 1 ∨ u % 3 = 2) with h|h
  · exact ⟨true, (4*u)/3, by change 4*u = _; omega⟩
  · exact ⟨false, (2*u)/3, by change 2*u = _; omega⟩

theorem Legal.toNative {w : Word} {e : Bool} {u x : ℕ}
    (h : Legal w x) (he : 2 ^ ecost e * u = 1 + 3*x) : Native w e u := by
  unfold Native
  rw [pow_add 2, mul_assoc, he]
  simpa only [Legal, Link, Nat.add_zero, mul_zero, mul_one] using h

theorem native_injective {w v : Word} {e f : Bool} {u b t : ℕ}
    (hlen : w.length = v.length)
    (hw : clk w + ecost e = t + ecost f)
    (hv : clk v + ecost e = t + ecost f)
    (hp : 2 ^ (clk w + ecost e) * u = bias w + 3 ^ w.length * (2 ^ ecost f * b))
    (hq : 2 ^ (clk v + ecost e) * u = bias v + 3 ^ v.length * (2 ^ ecost f * b)) :
    w = v := by
  have hc : clk w = clk v := by omega
  apply bias_injective hlen hc
  rw [hc,hlen] at hp
  exact Nat.add_right_cancel (hp.symm.trans hq)

end Extreme
