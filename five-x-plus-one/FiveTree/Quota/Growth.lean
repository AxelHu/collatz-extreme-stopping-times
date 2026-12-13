import Mathlib.Data.Nat.Choose.Sum
import FiveTree.Quota.Reserve
import FiveTree.Tables.Density

/-!
# A single menu arbitrarily close to the mode

We put two extra letters on each group of D ordinary choices, with
clock 6D+2. This leaves strict slack below 6 for the repaired table.
-/

namespace Five
open Real Filter Finset

/-- For N = floor(v*D), the D-th term is a mode in
(1+(v-1))^N. This gives the precise lower estimate without Stirling. -/
private theorem weight_bound {v : ℝ} (hv : 1 < v) {D N : ℕ} (hDN : D ≤ N)
    (hl : (N : ℝ) ≤ v*D) (hu : v*D < (N : ℝ)+1) :
    v ^ N ≤ ((N : ℝ)+1) * ((v-1)^(N-D) * (N.choose D : ℝ)) := by
  have hp : 0 < v - 1 := sub_pos.mpr hv
  have hv0 : 0 < v := lt_trans zero_lt_one hv
  let f := fun j : ℕ => (v-1)^(N-j) * (N.choose j : ℝ)
  have fnn (j : ℕ) : 0 ≤ f j := by dsimp [f]; positivity
  have recu (j : ℕ) (hj : j < N) :
      f (j+1) * (((j : ℝ)+1)*(v-1)) = f j * ((N : ℝ) - j) := by
    have hc := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq N j)
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub hj.le] at hc
    dsimp [f]
    rw [show N-j = N-(j+1)+1 by omega, pow_succ]
    calc
      _ = (v-1)^(N-(j+1)) * (v-1) * ((N.choose (j+1) : ℝ) * (j+1)) := by ring
      _ = _ := by rw [hc]; simp only [mul_assoc]
  have left (j : ℕ) (hj : j ≤ D) : f j ≤ f D := by
    induction hj using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ i hi ih =>
      refine le_trans ?_ ih
      apply (mul_le_mul_iff_left₀ (show 0 < ((i:ℝ)+1)*(v-1) by positivity)).mp
      rw [recu i (hi.trans_le hDN)]
      apply mul_le_mul_of_nonneg_left _ (fnn _)
      have h : (i:ℝ)+1 ≤ D := by exact_mod_cast hi
      linarith only [hu, mul_le_mul_of_nonneg_left h hv0.le]
  have right (j : ℕ) (hj : D ≤ j) (hjN : j ≤ N) : f j ≤ f D := by
    induction hj with
    | refl => exact le_rfl
    | @step i hi ih =>
      refine le_trans ?_ (ih (by omega))
      apply (mul_le_mul_iff_left₀ (show 0 < ((i:ℝ)+1)*(v-1) by positivity)).mp
      rw [recu i (by omega)]
      apply mul_le_mul_of_nonneg_left _ (fnn _)
      have h : (D:ℝ) ≤ i := by exact_mod_cast hi
      linarith only [hl, hv, mul_le_mul_of_nonneg_left h hv0.le]
  calc
    v ^ N = (1 + (v-1))^N := by rw [add_sub_cancel]
    _ = ∑ j ∈ range (N+1), f j := by rw [add_pow]; simp only [one_pow, one_mul, f]
    _ ≤ ∑ _j ∈ range (N+1), f D := by
      apply sum_le_sum
      intro j hj
      rcases le_total j D with h|h
      · exact left _ h
      · exact right _ h (Nat.le_of_lt_succ (mem_range.mp hj))
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]

theorem near_mode {B : ℕ} (hB : 0 < B) :
    ∃ s d : ℕ, 2 ≤ d ∧ d ≤ s ∧ (s:ℝ) < 6*d ∧
      5^d < (s-2).choose (d-2) ∧
      rate B*d < log (Book.factor d ((s-2).choose (d-2))) := by
  let K := 7 * exp (2 * (rate B + log 5))
  let c := 6*target-rate B
  have hk : 0 < K := by unfold K; positivity
  have hc : 0 < c := sub_pos.mpr (rate_lt B)
  obtain ⟨D,hd,h⟩ := ((eventually_ge_atTop 1).and (eventually_linear_exp hc hk)).exists
  have hd' : (1:ℝ) ≤ D := by exact_mod_cast hd
  have hp : (0:ℝ) < D := by linarith
  have he := log_lt_log (mul_pos hk hp) h
  rw [log_mul hk.ne' hp.ne',log_exp] at he
  unfold K c at he
  rw [log_mul (by norm_num) (exp_pos _).ne',log_exp,
    target,log_div (by norm_num) (by norm_num)] at he
  have hDN : D ≤ 6*D := by omega
  have hm : (0:ℝ) < (6*D).choose D := by exact_mod_cast Nat.choose_pos hDN
  have hw := weight_bound (by norm_num : (1:ℝ) < 6) hDN (by push_cast; linarith)
    (by push_cast; linarith)
  norm_num only [show (6:ℝ)-1 = 5 by norm_num] at hw
  have hb := log_le_log (by positivity) hw
  rw [log_pow, log_mul (by positivity) (by positivity),
    log_mul (by positivity) hm.ne', log_pow, Nat.cast_sub hDN] at hb
  push_cast at hb
  have hi : log (6*D+1) ≤ log 7 + log D := by
    rw [← log_mul (by norm_num) hp.ne']
    exact log_le_log (by positivity) (by linarith only [hd'])
  have hlog : rate B * (↑(D+2):ℝ) < log (Book.factor (D+2) ((6*D).choose D)) := by
    rw [Book.factor, log_div hm.ne' (by positivity), log_pow]
    push_cast
    linarith only [he,hb,hi]
  have hg := (mul_pos (rate_pos hB) (by positivity)).trans hlog
  have hu : (1:ℝ) < Book.factor (D+2) ((6*D).choose D) := by
    rw [← exp_zero, ←exp_log (show 0 < Book.factor (D+2) ((6*D).choose D)
      from Book.factor_pos _ (Nat.choose_pos hDN))]
    exact exp_lt_exp.mpr hg
  rw [Book.factor,lt_div_iff₀ (by positivity),one_mul] at hu
  refine ⟨6*D+2,D+2,by omega,by omega,by push_cast; linarith,?_,?_⟩
  · rw [Nat.add_sub_cancel,Nat.add_sub_cancel]
    exact_mod_cast hu
  · rw [Nat.add_sub_cancel,Nat.add_sub_cancel]
    exact hlog

end Five
