import ExtremeStopping.Inverse.Lift
import ExtremeStopping.Intervals.Step
import Mathlib.Algebra.Ring.Parity

/-!
# Real positive shortcut segments

The true inverse dynamics is on positive odd units. Segment bounds include
every intermediate shortcut day, not just the clock endpoints.
-/

namespace Extreme

structure UnitOdd (u : ℕ) : Prop where
  odd : Odd u
  unit : ¬ 3 ∣ u

theorem UnitOdd.pos {u : ℕ} (h : UnitOdd u) : 0 < u := by
  by_contra! hn
  exact h.unit (by simp [show u = 0 by omega])

structure Segment (u b n m : ℕ) : Prop where
  live : UnitOdd b
  run : T^[n] b = u
  safe : ∀ j < n, u ≤ 3 ^ m * T^[j] b
  lower : 2^n*u + 2^n ≤ 3^m*b + 2^n * 3^m
  upper : 3^m*b ≤ 2^n*u

theorem zeroSegment {u : ℕ} (hu : UnitOdd u) : Segment u u 0 0 where
  live := hu
  run := rfl
  safe := by intros; omega
  lower := by simp
  upper := by simp

theorem Segment.append {u a b s t j k : ℕ}
    (p : Segment u a s j) (q : Segment a b t k) :
    Segment u b (s+t) (j+k) := by
  refine ⟨q.live, ?_, ?_, ?_, ?_⟩
  · rw [Function.iterate_add_apply, q.run, p.run]
  · intro i hi
    rw [pow_add,mul_assoc]
    by_cases ht : i < t
    · have hu : u ≤ 3 ^ j * a := by
        by_cases hs : s = 0
        · have ha : a = u := by simpa [hs] using p.run
          rw [ha]
          exact Nat.le_mul_of_pos_left _ (by positivity)
        · simpa using p.safe 0 (by omega)
      exact hu.trans (Nat.mul_le_mul_left _ (q.safe _ ht))
    · obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt ht)
      rw [add_comm t, Function.iterate_add_apply, q.run]
      exact (p.safe _ (by omega)).trans
        (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by positivity)))
  · rw [pow_add,pow_add]
    have hs : 1 ≤ 2 ^ s := Nat.one_le_pow _ _ (by decide)
    have hk : 1 ≤ 3 ^ k := Nat.one_le_pow _ _ (by decide)
    have hx := Nat.mul_le_mul_left (2 ^ t) p.lower
    have hy := Nat.mul_le_mul_left (3 ^ j) q.lower
    have hw := Nat.mul_le_mul_left (3 ^ j * 2 ^ t)
      (show 3 ^ k + 2 ^ s ≤ 1 + 2 ^ s * 3 ^ k by nlinarith)
    nlinarith only [hx,hy,hw]
  · rw [pow_add,pow_add]
    have hx := Nat.mul_le_mul_left (2 ^ t) p.upper
    have hy := Nat.mul_le_mul_left (3 ^ j) q.upper
    nlinarith only [hx,hy]

@[simp] theorem T_double (x : ℕ) : T (2*x) = x := by
  unfold T
  simp

theorem even_run (u i j : ℕ) : T^[i] (2 ^ (i+j) * u) = 2 ^ j * u := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.succ_add, pow_succ', mul_assoc, Function.iterate_succ_apply, T_double, ih]

theorem stepSegment {u b a : ℕ} (ha : 0 < a) (he : 2 ^ a*u = 3*b + 1)
    (hb : ¬3 ∣ b) : Segment u b a 1 := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
  rw [pow_succ',mul_assoc] at he
  have ho : Odd b := ⟨b/2, by omega⟩
  have ht : T b = 2^a*u := by
    unfold T
    split <;> omega
  refine ⟨⟨ho,hb⟩, ?_, ?_, ?_, ?_⟩
  · rw [Function.iterate_succ_apply,ht]
    simpa using even_run u a 0
  · intro i hi
    rw [pow_one]
    cases i with
    | zero =>
      simp only [Function.iterate_zero_apply]
      have hp : u ≤ 2^a*u := Nat.le_mul_of_pos_left _ (by positivity)
      omega
    | succ i =>
      rw [Function.iterate_succ_apply,ht]
      have hh : T^[i] (2 ^ a * u) = 2 ^ (a-i) * u := by
        simpa [Nat.add_sub_of_le (by omega : i ≤ a)] using even_run u i (a-i)
      rw [hh]
      apply le_trans (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2^(a-i)))
      exact Nat.le_mul_of_pos_left _ (by decide)
  · rw [pow_succ' 2 a,mul_assoc 2 (2^a) u,he,pow_one]
    have hp : 1 ≤ 2 ^ a := Nat.one_le_pow _ _ (by decide)
    omega
  · rw [pow_succ' 2 a,mul_assoc 2 (2^a) u,he,pow_one]
    omega

end Extreme
