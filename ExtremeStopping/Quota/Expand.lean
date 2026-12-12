import ExtremeStopping.Quota.Spread
import ExtremeStopping.Quota.Reserve

/-!
# Exponentially many residual translations for a large trimmed mean
-/
namespace Extreme
open CollatzEntropyBlock Real Finset Filter
open scoped Classical
noncomputable section

theorem spread_counts {w z E H D : ℝ} (hw : 0 ≤ w)
    (hl : exp (H + D) ≤ w) (he : D ≤ E) (hi : w ≤ exp D*z) :
    exp H ≤ z ∧ w * exp (-E) ≤ z := by
  constructor
  · apply (mul_le_mul_iff_right₀ (exp_pos D)).mp
    rw [←exp_add,add_comm]
    exact hl.trans hi
  · calc
      _ ≤ w * exp (-D) := mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg he)) hw
      _ ≤ exp D*z*exp (-D) := mul_le_mul_of_nonneg_right hi (exp_pos _).le
      _ = z := by rw [mul_right_comm,←exp_add,add_neg_cancel,exp_zero,one_mul]

theorem trimmed_expansion {C B : ℕ} (hC : 11 ≤ C) (hB : 0 < B)
    {a : ℝ} (ha : 0 < a) (env : (trimmed hC hB).Envelope a) :
    (trimmed hC hB).Expansion a := by
  let p := log 2/(B:ℝ)
  let k := p / (2 * ratio C)
  have hK := ratio_pos C
  have hp : 0 < p := div_pos (log_pos (by norm_num)) (by positivity)
  have hk : 0 < k := by dsimp [k]; positivity
  refine ⟨k,hk,?_⟩
  intro e he N
  let u := min e (p/2)
  have hu : 0 < u := lt_min he (by positivity)
  obtain ⟨r,hr,hre,_⟩ := choose_small ha he C
  obtain ⟨N₁,h₁⟩ := env.1 r hr
  obtain ⟨N₂,h₂⟩ := eventually_atTop.1
    (eventually_linear_exp hu (by positivity : (0:ℝ)<2*((C:ℝ)+1)))
  let N₀ := max N (max N₁ (N₂+1))
  refine ⟨r,hr,1*((N₀+1)*(C+2)),?_⟩
  intro m hm _ _
  obtain ⟨cut⟩ := cut_exists (show 0 < 1 by decide) C N₀ m hm (one_dvd _)
  let l := cut.b
  let n := cut.h
  have hl : N₀ ≤ l := by simpa using cut.large
  have hln : l ≤ n := by simpa using cut.lo
  have hnl : n ≤ ratio C*l := by simpa using cut.hi
  have hs : C*l ≤ n := by simpa using cut.separate
  have lo : (1:ℝ) ≤ l := by exact_mod_cast (show 1 ≤ l by unfold N₀ at hl; omega)
  have l0 := zero_lt_one.trans_le lo
  have ln : (l:ℝ) ≤ n := by exact_mod_cast hln
  have n0 := l0.trans_le ln
  have nh : (n:ℝ) ≤ ratio C * (l:ℝ) := by exact_mod_cast hnl
  have hd : u*l ≤ e*n := mul_le_mul (min_le_left _ _) ln l0.le he.le
  have hkn : k*n ≤ p*l/2 := by
    dsimp [k]
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left nh hp.le]
  have hw : exp (k*n + u*l) ≤ (quota B l : ℝ) := by
    apply (le_log_iff_exp_le (quota_pos_real B l)).mp
    refine le_trans ?_ (quota_log hB l).1
    rw [show (l:ℝ) / B * log 2 = p*l by unfold p; ring]
    linarith only [hkn,mul_le_mul_of_nonneg_right (show u ≤ p/2 from min_le_right _ _) l0.le]
  have hpoly : 2*((↑(C*l):ℝ)+1) ≤ exp (u*l) := by
    refine le_trans ?_ (h₂ l (by unfold N₀ at hl; omega)).le
    push_cast
    linarith only [lo]
  have hsmall : log ((↑(C*l):ℝ)+1) ≤ e*n := by
    apply (log_le_iff_le_exp (by positivity)).mpr
    refine le_trans ?_ (hpoly.trans (exp_le_exp.mpr hd))
    linarith only [Nat.cast_nonneg (α:=ℝ) (C*l)]
  refine ⟨l,n,by simpa using cut.eq,by unfold N₀ at hl; omega,hln,⟨{
    low := trivial
    high := trivial
    p := ()
    q := ()
    b := C*l
    small := hsmall
    v := fun c => scale n c.val
    inj := fun _ => scale_inj _ _
    J := fun xc => (bestLot C B l xc.1.val).image (offset n xc.1.val)
    shifts := ?_ }⟩⟩
  intro x y ht
  obtain ⟨hlo,c,U,hU,hsize,hf⟩ := trimmed_spread hC hB x.val y hr n0 ln ht
    (h₁ l (by unfold N₀ at hl; omega) trivial () x.val)
    (h₁ n (by unfold N₀ at hl; omega) trivial ())
  constructor
  · change (a-e)*l ≤ meanPrice C B l x.val
    linarith only [hlo,small_both hnl hr hre,mul_pos hr n0]
  · have hq : (quota B l:ℝ) ≤ exp (u*l) * U.card := by
      rw [←bestLot_card hC hB l x.val]
      exact hsize.trans (mul_le_mul_of_nonneg_right hpoly (Nat.cast_nonneg _))
    obtain ⟨hcard,hfull⟩ := spread_counts (quota_pos_real B l).le hw hd hq
    rw [←bestLot_card hC hB l x.val] at hfull
    have hc : c.val ≤ n := le_trans (Nat.le_of_lt_succ c.isLt) hs
    have hgood (w : Word) (h : w ∈ U) :
        w.length = l ∧ clk w = c.val ∧ Legal w x.val := by
      obtain ⟨h₁,_,h₂⟩ := bestLot_cheap hC hB (hU h)
      exact ⟨h₁,(hf w h).1,h₂⟩
    refine ⟨c,shift_subset y hU hgood (power_cut hc) hcard hfull
      (fun z => (a-e)*n ≤ meanPrice C B n z.val) ?_⟩
    intro w h
    linarith only [(hf w h).2,mul_le_mul_of_nonneg_right (small_right hr hre) n0.le,mul_pos hr n0]
end
end Extreme
