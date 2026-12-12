import ExtremeStopping.Tables.Retain
import ExtremeStopping.Inverse.Shift
import ExtremeStopping.Transport.Squeeze

/-!
# Uniform subexponential upper bounds on table densities

For each fixed d,M,L this includes the full collection of tables,
including the ones that will be selected by the repair procedure.
-/

namespace Extreme.Book
open CollatzEntropyBlock Real Finset Filter
open scoped Classical
noncomputable section

variable {d M L : ℕ}

theorem density_expansion (hd : 0 < d) (hM : 0 < M) (hcount : 3^d ≤ M)
    {a : ℝ} (ha : 0 < a) (env : (price d M L hd hM).Envelope a) :
    (price d M L hd hM).Expansion a := by
  let k := a / (4 * ratio L)
  have hK := ratio_pos L
  have hk : 0 < k := by dsimp [k]; positivity
  refine ⟨k,hk,?_⟩
  intro e he N
  obtain ⟨r,hr,hre,hra⟩ := choose_small ha he L
  have ra := small_right hr hra
  have re := small_right hr hre
  obtain ⟨N₁,h₁⟩ := env.1 r hr
  obtain ⟨N₂,h₂⟩ := exists_nat_gt (log 2/r)
  let N₀ := max N (max N₁ (N₂+1))
  refine ⟨r,hr,d*((N₀+1)*(L+2)),?_⟩
  intro m hm hv t
  obtain ⟨cut⟩ := cut_exists hd L N₀ m hm hv
  let b := cut.b
  let j := cut.h
  let l := d*b
  let n := d*j
  have hl : N₀ ≤ l := cut.large
  have hln : l ≤ n := cut.lo
  have hnl : n ≤ ratio L*l := cut.hi
  have hsep : 2^time t b ≤ 3^n := power_cut ((time_max t b).trans cut.separate)
  have l0 : (0:ℝ) < l := by exact_mod_cast (show 0 < l by unfold N₀ at hl; omega)
  have ln : (l:ℝ) ≤ n := by exact_mod_cast hln
  have n0 := l0.trans_le ln
  have nh : (n:ℝ) ≤ ratio L * (l:ℝ) := by exact_mod_cast hnl
  have rn : log 2 ≤ r*n := by
    rw [mul_comm]
    exact (div_le_iff₀ hr).mp (h₂.le.trans
      (by exact_mod_cast (show N₂ ≤ n by unfold N₀ at hl; omega)))
  have ea := small_both hnl hr hra
  have ee := small_both hnl hr hre
  have hkn : k*n ≤ a*l/4 := by
    dsimp [k]
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left nh ha.le]
  have hlow (x : ℕ) : topLog (density t b x) ≤ (a+r)*l := by
    rw [← aligned_score _ hd hM]
    exact h₁ l (by unfold N₀ at hl; omega) (dvd_mul_right d b) t x
  have hhigh (z : ℕ) : topLog (density (tail t b) j z) ≤ (a+r)*n := by
    rw [← aligned_score _ hd hM]
    exact h₁ n (by unfold N₀ at hl; omega) (dvd_mul_right d j) _ z
  refine ⟨l,n,cut.eq,by unfold N₀ at hl; omega,hln,⟨{
    low := dvd_mul_right d b
    high := dvd_mul_right d j
    p := t
    q := tail t b
    b := 0
    small := by simp; positivity
    v := fun _ => scale n (time t b)
    inj := fun _ => scale_inj _ _
    J := fun xc => (legalLot t b xc.1.val).image (offset n xc.1.val)
    shifts := ?_ }⟩⟩
  intro x y ht
  have hwhole : exp ((a-r)*((l:ℝ)+n)) ≤ density t (b+j) (x.val + 3^l*y.val) := by
    apply topLog_lower (mul_pos (by linarith only [hr,ra]) (add_pos l0 n0))
    rw [← aligned_score _ hd hM,Nat.mul_add]
    exact ht
  have hp := positive_prefix t hM b j x.val y hr.le ln hwhole hhigh
  have hm := positive_mean t hM b j x.val y hr.le ln hwhole (hlow x.val)
  constructor
  · change (a-e)*l ≤ (price d M L hd hM).score t (d*b) _
    rw [aligned_score _ hd hM]
    refine (le_log_iff_exp_le (by positivity : 0 < max 1 (density t b x.val))).mpr ?_
    refine (exp_le_exp.mpr ?_).trans (hp.trans (le_max_right _ _))
    linarith only [ee,mul_pos hr n0]
  · obtain ⟨T,hT,hsize,hf⟩ := retained (legalLot t b x.val)
      (fun w => density (tail t b) j (residual x.val w y).val) rn hm
      (fun w _ => topLog_to_exp (by rw [←add_mul]; exact hhigh _))
    have hraw : exp (a*l-3*r*n) ≤ (legalLot t b x.val).card := by
      refine hp.trans ?_
      exact div_le_self (count_nn _ _ _) (one_le_pow₀ (factor_one hcount))
    have hcard : exp (k*n) ≤ T.card := by
      refine le_trans ?_ hsize
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hraw (exp_pos _).le)
      rw [←exp_add,exp_le_exp]
      linarith only [hkn,ea,mul_pos ha l0]
    have hfull : ((legalLot t b x.val).card:ℝ) * exp (-(e*n)) ≤ T.card := by
      refine (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (Nat.cast_nonneg _)).trans hsize
      linarith only [mul_le_mul_of_nonneg_right re n0.le,mul_pos hr n0]
    have hw (w : Word) (hw' : w ∈ T) :
        w.length = l ∧ clk w = time t b ∧ Legal w x.val := by
      obtain ⟨h₁,h₂⟩ := mem_meet.mp (hT hw')
      have hg := homogeneous t b w h₁
      exact ⟨hg.1,hg.2,h₂⟩
    refine ⟨0,shift_subset y hT hw hsep hcard hfull (fun z =>
      (a-e)*n ≤ (price d M L hd hM).score (tail t b) n z.val) ?_⟩
    intro w hw'
    dsimp only [n]
    rw [aligned_score _ hd hM]
    apply (le_log_iff_exp_le (by positivity : 0 < max 1 (density (tail t b) j
      (residual x.val w y).val))).mpr
    refine (exp_le_exp.mpr ?_).trans ((hf _ hw').trans (le_max_right _ _))
    change (a-e)*n ≤ a*n-4*(r*n)
    linarith only [mul_le_mul_of_nonneg_right re n0.le,mul_pos hr n0]

theorem flat (hd : 0 < d) (hcount : 3^d ≤ M) (L : ℕ)
    {e : ℝ} (he : 0 < e) :
    ∃ N : ℕ, ∀ b ≥ N, ∀ (t : Book d M L) x, density t b x ≤ exp (e*b) := by
  have hM : 0 < M := lt_of_lt_of_le (by positivity) hcount
  let P := price d M L hd hM
  have hδ : 0 < e/d := by positivity
  have hno : ¬ P.cofinal (e/d) := by
    intro hc
    obtain ⟨a,hda,env⟩ := P.envelope_of_cofinal hc
    have ha := hδ.trans_le hda
    exact P.squeeze ha env (density_saving hd hM ha env) (density_expansion hd hM hcount ha env)
  unfold Price.cofinal at hno
  push Not at hno
  obtain ⟨N,hN⟩ := hno
  refine ⟨N,?_⟩
  intro b hb t x
  apply topLog_to_exp
  rw [← aligned_score _ hd hM]
  have heq : e/d * (↑(d*b):ℝ) = e*b := by push_cast; field_simp
  rw [←heq]
  exact (hN (d*b) (hb.trans (Nat.le_mul_of_pos_left b hd)) (dvd_mul_right d b) t x).le

end
end Extreme.Book
