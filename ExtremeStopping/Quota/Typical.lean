import ExtremeStopping.Tables.Flat
import ExtremeStopping.Tables.Repair
import ExtremeStopping.Quota.Mean

/-!
# Cheap average quotas on long typical blocks

A sufficiently large penalty multiplier covers the entire fallback price
if the repaired fibre fails to reach the prescribed quota. Thus there is
no stochastic exceptional set to couple or discard.
-/

namespace Extreme
open CollatzEntropyBlock Real Finset Filter
open scoped Classical
noncomputable section

def Typical (C B : ℕ) (w : ℝ) : Prop :=
  ∀ N : ℕ, ∃ n ≥ N,
    (∑ x : Block n, meanPrice C B n x.val) ≤ Fintype.card (Block n) * (w*n)

namespace Book
variable {d M L C B : ℕ}

theorem pressure_pos (h : 3^d < M) : 0 < log (factor d M) := by
  apply log_pos
  rw [factor,lt_div_iff₀ (by positivity),one_mul]
  exact_mod_cast h

theorem quota_choice (d : ℕ) {g : ℝ} (hg : 0 < g) :
    ∃ B : ℕ, 0 < B ∧ ∃ N : ℕ, ∀ b ≥ N, log (quota B (d*b)) ≤ (g/2)*b := by
  have hl := log_pos (by norm_num : (1:ℝ)<2)
  obtain ⟨a,ha⟩ := exists_nat_gt (d*log 2/(g/4))
  let B := a+1
  have hp : 0 < B := by dsimp [B]; omega
  have hB : (0:ℝ)<B := by exact_mod_cast hp
  obtain ⟨N,hN⟩ := exists_nat_gt (log 2/(g/4))
  refine ⟨B,hp,N,?_⟩
  intro b hb
  have h1 : d*log 2 ≤ (g/4)*B := by
    rw [mul_comm (g/4)]
    exact (div_le_iff₀ (by positivity)).mp (ha.le.trans (by exact_mod_cast Nat.le_succ a))
  have h2 : log 2 ≤ (g/4)*b := by
    rw [mul_comm (g/4)]
    exact (div_le_iff₀ (by positivity)).mp (hN.le.trans (by exact_mod_cast hb))
  refine (quota_log hp (d*b)).2.trans ?_
  rw [Nat.cast_mul,add_mul,one_mul,div_mul_eq_mul_div]
  have h3 : ((d:ℝ)*b*log 2)/B ≤ (g/4)*b := by
    rw [div_le_iff₀ hB]
    linarith only [mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α:=ℝ) b)]
  linarith only [h2,h3]

theorem menu_cap (hd : 0 < d) (hC : 11 ≤ C) (hmax : L ≤ C) (hB : 0 < B)
    (t : Book d M L) (b x : ℕ) (h : quota B (d*b) ≤ (legalLot t b x).card) :
    meanPrice C B (d*b) x ≤ time t b := by
  have hword (w : Word) (hw : w ∈ legalLot t b x) :
      Cheap C (d*b) x w ∧ clk w = time t b := by
    obtain ⟨hf,hx⟩ := mem_meet.mp hw
    obtain ⟨hl,hs⟩ := homogeneous t b w hf
    exact ⟨⟨hl,hs.le.trans ((time_max t b).trans
      (Nat.mul_le_mul hmax (Nat.le_mul_of_pos_left _ hd))),hx⟩,hs⟩
  have hh := meanPrice_best hC hB (fun w hw => (hword w hw).1) h
  have e : (∑ w ∈ legalLot t b x, (clk w:ℝ)) =
      ∑ _w ∈ legalLot t b x, (time t b:ℝ) :=
    sum_congr rfl fun w hw => by rw [(hword w hw).2]
  rw [e,sum_const,nsmul_eq_mul] at hh
  have hpos := (quota_pos B (d*b)).trans_le h
  exact (mul_le_mul_iff_right₀ (by exact_mod_cast hpos :
    (0:ℝ) < (legalLot t b x).card)).mp hh

theorem underquota {b x : ℕ} (t : Book d M L) (hM : 0 < M)
    (hquota : log (quota B (d*b)) ≤ (log (factor d M)/2)*b)
    (small : (legalLot t b x).card < quota B (d*b)) (hp : 0 < density t b x) :
    log (density t b x) ≤ -(log (factor d M)/2*b) := by
  have h0 := factor_pos d hM
  have h1 : 0 < count t b x := (div_pos_iff_of_pos_right (pow_pos h0 b)).mp hp
  have hs : count t b x ≤ quota B (d*b) := by unfold count; exact_mod_cast small.le
  have hl := (log_le_log h1 hs).trans hquota
  rw [density,log_div h1.ne' (pow_pos h0 b).ne',log_pow]
  linarith only [hl]

theorem expense (hd : 0 < d) (hM : 0 < M) (hC : 11 ≤ C) (hmax : L ≤ C)
    (hB : 0 < B) (t : Book d M L) (b x : ℕ)
    (hquota : log (quota B (d*b)) ≤ (log (factor d M)/2)*b)
    {z q : ℝ} (hz : 0 ≤ z) (hq : 0 ≤ q)
    (hpay : (C:ℝ)*d ≤ q*(log (factor d M)/2))
    (hp : 0 < density t b x) (hcap : density t b x ≤ exp z) :
    meanPrice C B (d*b) x ≤ penalty t q b x + q*z := by
  by_cases h : quota B (d*b) ≤ (legalLot t b x).card
  · refine (menu_cap hd hC hmax hB t b x h).trans ?_
    have hl := (log_le_iff_le_exp hp).mpr hcap
    unfold penalty
    linarith only [mul_le_mul_of_nonneg_left hl hq]
  · have hl := underquota t hM hquota (lt_of_not_ge h) hp
    refine (meanPrice_le hC hB (d*b) x).trans ?_
    rw [Nat.cast_mul,penalty]
    linarith only [mul_le_mul_of_nonneg_left hl hq, mul_nonneg hq hz,
      Nat.cast_nonneg (α:=ℝ) (time t b),
      mul_le_mul_of_nonneg_right hpay (Nat.cast_nonneg (α:=ℝ) b)]

theorem typical_with {s H : ℕ} (hd : 0 < d) (hM : 3^d < M)
    (hC : 11 ≤ C) (hmax : L ≤ C) (hB : 0 < B)
    {N₁ : ℕ} (hquota : ∀ b ≥ N₁, log (quota B (d*b)) ≤ (log (factor d M)/2)*b)
    (hH : 0 < H) (hpay : (C:ℝ)*d ≤ H*(log (factor d M)/2))
    (A : Batch d M L) (op : Repairs A s H)
    {w : ℝ} (hw : (s:ℝ) < w*d) : Typical C B w := by
  have hp := pressure_pos hM
  have hM₀ : 0 < M := lt_trans (by positivity) hM
  let gap := (w*d-s)/2
  have hgap : 0 < gap := div_pos (sub_pos.mpr hw) (by norm_num)
  have hHr : (0:ℝ) < H := by exact_mod_cast hH
  let τ := gap / H
  have hτ : 0 < τ := by unfold τ; positivity
  obtain ⟨q,hq,repair⟩ := deterministic_repair (Block d) hτ
  have hq₀ := zero_lt_one.trans_le hq
  let e := gap / (H*q)
  have he : 0 < e := by unfold e; positivity
  obtain ⟨N₂,hcap⟩ := flat hd hM.le L he
  have hpay' : (C:ℝ)*d ≤ (H*q)*(log (factor d M)/2) := hpay.trans
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hHr.le hq) (by positivity))
  intro N
  let b := N + N₁ + N₂
  have hnb : N ≤ b := by unfold b; omega
  have hb₁ : N₁ ≤ b := by unfold b; omega
  have hb₂ : N₂ ≤ b := by unfold b; omega
  refine ⟨d*b,hnb.trans (Nat.le_mul_of_pos_left _ hd),?_⟩
  obtain ⟨T,hpos,hsum⟩ := accrue hM₀ op hq₀.le repair b
  refine (sum_le_sum (s:=univ) (fun x _ => expense hd hM₀ hC hmax hB (T x) b x.val
    (hquota b hb₁) (by positivity : 0 ≤ e*b) (by positivity : 0 ≤ H*q) hpay'
    (hpos x) (hcap b hb₂ _ _))).trans ?_
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,Nat.cast_mul]
  have eq₁ : H*τ = gap := mul_div_cancel₀ _ hHr.ne'
  have eq₂ : (H*q)*(e*b) = gap*b := by
    rw [← mul_assoc,show H*q*e=gap from mul_div_cancel₀ _ (mul_pos hHr hq₀).ne']
  rw [eq₁] at hsum
  rw [eq₂]
  dsimp [gap] at hsum ⊢
  linarith only [hsum]

/-- A single choice of quota and cap works for every target average
strictly larger than the base clock per trit. -/
theorem typical_menu {d s : ℕ} (hd : 2 ≤ d) (hs : d ≤ s)
    (hM : 3^d < (s-2).choose (d-2)) :
    ∃ C B : ℕ, 11 ≤ C ∧ 0 < B ∧ ∀ w : ℝ, (s:ℝ)<w*d → Typical C B w := by
  let M := (s-2).choose (d-2)
  let C := 11+(s+2*3^d)
  have hC : 11 ≤ C := by unfold C; omega
  have hmax : s+2*3^d ≤ C := by unfold C; omega
  have hp := pressure_pos hM
  let g := log (factor d M)
  obtain ⟨B,hB,N,hq⟩ := quota_choice d hp
  obtain ⟨u,hu⟩ := exists_nat_gt ((C:ℝ)*d/(g/2))
  let H := u + 2*3^d
  have hH : 0 < H := by dsimp [H]; positivity
  have hpay : (C:ℝ)*d ≤ H*(g/2) := by
    apply (div_le_iff₀ (half_pos hp)).mp
    exact hu.le.trans (by exact_mod_cast (show u ≤ H by unfold H; omega))
  obtain ⟨A,op⟩ := repairs_of_menu hd hs (show 2*3^d ≤ H by unfold H; omega)
  exact ⟨C,B,hC,hB,fun _ hw => typical_with (by omega) hM hC hmax hB hq hH hpay A op hw⟩

end Book
end
end Extreme
