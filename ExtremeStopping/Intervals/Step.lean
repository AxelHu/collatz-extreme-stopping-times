import Mathlib.Logic.Function.Iterate

namespace Extreme

def T (b : ℕ) : ℕ := if b % 2 = 0 then b / 2 else (3*b+1)/2

def First (b z n : ℕ) : Prop := T^[n] b = z ∧ ∀ j < n, T^[j] b ≠ z

end Extreme
