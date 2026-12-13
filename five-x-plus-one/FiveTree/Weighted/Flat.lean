import FiveTree.Weighted.Saving
import FiveTree.Weighted.Clock
import FiveTree.Inverse.Shift
import FiveTree.Transport.Squeeze
import FiveTree.Quota.Reserve

/-!
# Uniform subexponential tilted mass

The prefix is shorter than the suffix by a fixed factor. Clock
concentration and injective translation occur before taking any limit.
-/

namespace Five.Tilt
open FiveEntropy Real Finset Filter
open scoped Classical
noncomputable section

theorem expansion {a : ℝ} (ha : 0 < a) (env : price.Envelope a) : price.Expansion a := by
  let κ := a / (4 * ratio 64)
  have hK := ratio_pos 64
  have hk : 0 < κ := by dsimp [κ]; positivity
  refine ⟨κ,hk,?_⟩
  intro e he N
  obtain ⟨r,hr,hre,hra⟩ := choose_small ha he 64
  have ra := small_right hr hra
  have re := small_right hr hre
  obtain ⟨N₁,h₁⟩ := env.1 r hr
  obtain ⟨N₂,h₂⟩ := eventually_atTop.1
    (eventually_linear_exp hr (by norm_num : (0:ℝ)<130))
  let N₀ := max N (max N₁ (N₂+1))
  refine ⟨r,hr,1*((N₀+1)*(64+2)),?_⟩
  intro m hm _ k
  obtain ⟨cut⟩ := cut_exists (show 0 < 1 by decide) 64 N₀ m hm (one_dvd _)
  let l := cut.b
  let n := cut.h
  have hl : N₀ ≤ l := by simpa using cut.large
  have hln : l ≤ n := by simpa using cut.lo
  have hnl : n ≤ ratio 64*l := by simpa using cut.hi
  have hs : 64*l ≤ n := by simpa using cut.separate
  have lo : (1:ℝ) ≤ l := by exact_mod_cast (show 1 ≤ l by unfold N₀ at hl; omega)
  have l0 := zero_lt_one.trans_le lo
  have ln : (l:ℝ) ≤ n := by exact_mod_cast hln
  have n0 := l0.trans_le ln
  have nh : (n:ℝ) ≤ ratio 64 * (l:ℝ) := by exact_mod_cast hnl
  have hpoly : 2*((↑(64*l):ℝ)+1) ≤ exp (r*n) := by
    refine le_trans ?_ (h₂ n (by unfold N₀ at hl; omega)).le
    push_cast
    linarith only [lo,ln]
  have hsmall : log ((↑(64*l):ℝ)+1) ≤ e*n := by
    apply (log_le_iff_le_exp (by positivity)).mpr
    refine le_trans ?_ (hpoly.trans (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by linarith only [re,hr]) n0.le)))
    linarith only [Nat.cast_nonneg (α:=ℝ) (64*l)]
  have ea := small_both hnl hr hra
  have ee := small_both hnl hr hre
  have hkn : κ*n ≤ a*l/4 := by
    dsimp [κ]
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left nh ha.le]
  have hlow (x : ℕ) : μ k l x ≤ exp (a*l+r*n) := by
    refine (topLog_to_exp (h₁ l (by unfold N₀ at hl; omega) trivial k x)).trans ?_
    exact exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left ln hr.le])
  have hhigh (z : ℕ) : μ k n z ≤ exp (a*n+r*n) := by
    rw [←add_mul]
    exact topLog_to_exp (h₁ n (by unfold N₀ at hl; omega) trivial k z)
  refine ⟨l,n,by simpa using cut.eq,by unfold N₀ at hl; omega,hln,⟨{
    low := trivial
    high := trivial
    p := k
    q := k
    b := 64*l
    small := hsmall
    v := fun c => scale n c.val
    inj := fun _ => scale_inj _ _
    J := fun xc => (part k l xc.1.val xc.2.val).image (offset n xc.1.val)
    shifts := ?_ }⟩⟩
  intro x y ht
  have hwhole : exp (a*l+a*n-2*(r*n)) ≤ μ k (l+n) (x.val + 5^l*y.val) := by
    refine le_trans ?_ (topLog_lower
      (mul_pos (by linarith only [hr,ra] : 0<a-r) (add_pos l0 n0)) ht)
    exact exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left ln hr.le])
  constructor
  · change (a-e)*l ≤ topLog (μ k l _)
    refine (le_log_iff_exp_le (by positivity : 0 < max 1 (μ k l x.val))).mpr ?_
    apply (mul_le_mul_iff_left₀ (exp_pos (a*n+r*n))).mp
    rw [←exp_add]
    refine (exp_le_exp.mpr ?_).trans (hwhole.trans ((cap k l n x.val y hhigh).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (exp_pos _).le)))
    linarith only [ee,mul_pos hr n0]
  · rw [disintegrate] at hwhole
    obtain ⟨c,T,hT,hsize,hfull,hf⟩ := concentrated
      (fun w => μ k n (residual x.val w y).val) (mul_pos hr n0)
      (by linarith only [ea] : 20*(r*n) ≤ a*l) hpoly
      (fun w => hhigh _) (hlow x.val) hwhole
    have hcard : exp (κ*n) ≤ T.card := by
      exact (exp_le_exp.mpr (by linarith only [hkn,ea,mul_pos ha l0])).trans hsize
    have hc : c.val ≤ n := le_trans (Nat.le_of_lt_succ c.isLt) hs
    have hgood (w : Word) (h : w ∈ T) :
        w.length = l ∧ clk w = c.val ∧ Legal w x.val := known (hT h)
    refine ⟨c,shift_subset y hT hgood (power_cut hc) hcard ?_
      (fun z => (a-e)*n ≤ topLog (μ k n z.val)) ?_⟩
    · refine (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (Nat.cast_nonneg _)).trans hfull
      linarith only [mul_le_mul_of_nonneg_right re n0.le,mul_pos hr n0]
    · intro w hw
      apply (le_log_iff_exp_le (by positivity : 0 < max 1 (μ k n
        (residual x.val w y).val))).mpr
      refine (exp_le_exp.mpr ?_).trans ((hf w hw).trans (le_max_right _ _))
      linarith only [mul_le_mul_of_nonneg_right re n0.le,mul_pos hr n0]

theorem flat {e : ℝ} (he : 0 < e) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ k x, μ k n x ≤ exp (e*n) := by
  have hno : ¬ price.cofinal e := by
    intro hc
    obtain ⟨a,hda,env⟩ := price.envelope_of_cofinal hc
    have ha := he.trans_le hda
    exact price.squeeze ha env (saving ha env) (expansion ha env)
  unfold Price.cofinal at hno
  push Not at hno
  obtain ⟨N,hN⟩ := hno
  exact ⟨N,fun n hn k x => topLog_to_exp (hN n hn trivial k x).le⟩

end
end Five.Tilt
