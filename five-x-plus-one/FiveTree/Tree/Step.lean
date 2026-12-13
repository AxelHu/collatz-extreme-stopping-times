import FiveTree.Inverse.Code
import Mathlib.Logic.Function.Iterate
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Finset.Union

/-!
# The integer map and its exact fibres

No sign restriction, pruning or first-hit condition is used.
-/

namespace Five
open Finset
open scoped Classical

def T (b : ℤ) : ℤ := if b % 2 = 0 then b / 2 else (5*b+1)/2

theorem T_even {b : ℤ} (hb : b%2 = 0) : b = 2*T b := by
  rw [T,if_pos hb]
  omega

theorem T_odd {b : ℤ} (hb : b%2 ≠ 0) : 2*T b = 5*b+1 := by
  rw [T,if_neg hb]
  omega

theorem T_double (y : ℤ) : T (2*y) = y := by simp [T]

theorem T_pad (y : ℤ) (r : ℕ) : T^[r] (2^r*y) = y := by
  induction r with
  | zero => simp
  | succ r ih => rw [Function.iterate_succ_apply,pow_succ',mul_assoc,T_double,ih]

def parents (z : ℤ) : Finset ℤ :=
  ({2*z,(2*z-1)/5} : Finset ℤ).filter fun y => T y = z

@[simp] theorem mem_parents {y z : ℤ} : y ∈ parents z ↔ T y = z := by
  rw [parents,mem_filter]
  apply and_iff_right_of_imp
  rintro rfl
  rw [mem_insert,mem_singleton]
  by_cases he : y%2=0
  · exact Or.inl (T_even he)
  · exact Or.inr (by rw [T_odd he]; omega)

def leaves (z : ℤ) : ℕ → Finset ℤ
  | 0 => {z}
  | n+1 => (leaves z n).biUnion parents

@[simp] theorem mem_leaves {y z : ℤ} {n : ℕ} :
    y ∈ leaves z n ↔ T^[n] y = z := by
  induction n generalizing y with
  | zero => simp [leaves]
  | succ n ih => simp [leaves,mem_biUnion,ih,Function.iterate_succ_apply]

/-- One of the four positions fixes the phase at a unit target. -/
def Key (z : ℤ) (e : Fin 4) : Prop := 2^(1+e.val)*z ≡ 1 [ZMOD 5]

theorem has_key {z : ℤ} (hz : ¬ 5 ∣ z) : ∃ e : Fin 4, Key z e := by
  have h : z%5=1 ∨ z%5=2 ∨ z%5=3 ∨ z%5=4 := by omega
  rcases h with h|h|h|h
  · exact ⟨3,by norm_num [Key,Int.ModEq]; omega⟩
  · exact ⟨2,by norm_num [Key,Int.ModEq]; omega⟩
  · exact ⟨0,by norm_num [Key,Int.ModEq]; omega⟩
  · exact ⟨1,by norm_num [Key,Int.ModEq]; omega⟩

theorem period (k : ℕ) : (2:ℤ)^(4*k) ≡ 1 [ZMOD 5] := by
  simpa only [pow_mul,one_pow] using (show (2:ℤ)^4 ≡ 1 [ZMOD 5] by decide).pow k

theorem parity_pow (k : ℕ) : (5:ℤ)^k ≡ 1 [ZMOD 2] := by
  simpa only [one_pow] using (show (5:ℤ) ≡ 1 [ZMOD 2] by decide).pow k

end Five
