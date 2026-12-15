import ExtremeStopping.Classes.Bridge
import ExtremeStopping.Intervals.Supply

/-! A fixed class bridge preserves the logarithmic margins, and precludes early visits. -/

namespace Extreme.Classes

open Real Finset Filter

private theorem after_one (j : ℕ) : T^[j] 1 ≤ 2 := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    rw [T]
    split <;> omega

lemma first_extend {x y k n : ℕ} (hy : 2 < y) (he : T^[k] x = y) (hf : First y 1 n) :
    First x 1 (n+k) := by
  refine ⟨by rw [Function.iterate_add_apply,he,hf.1],?_⟩
  intro j hj h0
  by_cases hjk : j < k
  · have hi := after_one (k-j)
    rw [←h0,←Function.iterate_add_apply,Nat.sub_add_cancel hjk.le,he] at hi
    omega
  · apply hf.2 (j-k) (by omega)
    rw [←he,←Function.iterate_add_apply,Nat.sub_add_cancel (by omega),h0]

/-- A single entry step here is a fixed bridge of k shortcut iterations.
The index d is fixed at the time the starting residue is chosen. -/
theorem place {x y m n k d : ℕ} {A X : ℝ} (hA : 1 < A) (hX : 0 < X)
    (hm : d ≤ m) (hn : k ≤ n)
    (hx : 0 < x) (hu : 3^d*x ≤ 2^k*y) (hl : 2^k*y ≤ 3^d*x+3^d*2^k)
    (hy : exp (-(log A/8)) * 2^(n-k) ≤ (y:ℝ)*3^(m-d))
    (hy' : (y:ℝ)*3^(m-d) ≤ 2^(n-k))
    (h1 : log X+log A/4 < n*log 2-m*log 3)
    (h2 : n*log 2-m*log 3 ≤ log X+log A/2)
    (h3 : (2:ℝ)^k ≤ X*(exp (log A/8)-1))
    (h4 : 2^k*(2:ℝ) < X) :
    X ≤ x ∧ (x:ℝ) < A*X ∧ 2 < y := by
  have hx' : 0 < (x:ℝ) := by positivity
  have ha := log_pos hA
  have hp : 0 < A := by linarith only [hA]
  have hh : (3:ℝ)^d*x ≤ 2^k*y := by exact_mod_cast hu
  have hh' : (2:ℝ)^k*y ≤ 3^d*x+3^d*2^k := by exact_mod_cast hl
  have lo : exp (-(log A/8)) * 2^n ≤ ((x:ℝ)+2^k)*3^m := by
    rw [← Nat.sub_add_cancel hn,← Nat.sub_add_cancel hm,pow_add,pow_add]
    linarith only [mul_le_mul_of_nonneg_right hy (by positivity : (0:ℝ) ≤ 2^k),
      mul_le_mul_of_nonneg_right hh' (by positivity : (0:ℝ) ≤ 3^(m-d))]
  have up : (x:ℝ)*3^m ≤ 2^n := by
    rw [← Nat.sub_add_cancel hn,← Nat.sub_add_cancel hm,pow_add,pow_add]
    linarith only [mul_le_mul_of_nonneg_right hy' (by positivity : (0:ℝ) ≤ 2^k),
      mul_le_mul_of_nonneg_right hh (by positivity : (0:ℝ) ≤ 3^(m-d))]
  have lo' := log_le_log (by positivity) lo
  have up' := log_le_log (by positivity) up
  rw [log_mul (by positivity) (by positivity),log_exp,log_pow,
    log_mul (by positivity) (by positivity),log_pow] at lo'
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow] at up'
  have hs : X*exp (log A/8) ≤ x+(2:ℝ)^k := by
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_mul (by positivity) (by positivity),log_exp]
    linarith only [lo',h1]
  have hlow : X ≤ x := by linarith only [hs,h3]
  refine ⟨hlow,?_,?_⟩
  · apply (log_lt_log_iff (by positivity) (by positivity)).mp
    rw [log_mul hp.ne' hX.ne']
    linarith only [up',h2,ha]
  · have hxy : (x:ℝ) ≤ 2^k*y :=
      (le_mul_of_one_le_left hx'.le (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 3))).trans hh
    have hh'' := (mul_lt_mul_iff_right₀ (by positivity : (0:ℝ) < 2^k)).mp
      (h4.trans_le (hlow.trans hxy))
    exact_mod_cast hh''

end Extreme.Classes
