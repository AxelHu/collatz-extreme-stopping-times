import FiveTree.Tables.Flat
import FiveTree.Tables.Repair
import FiveTree.Quota.Mean

/-!
# Cheap average quotas on long typical blocks

A sufficiently large penalty multiplier covers the entire fallback price
if the repaired fibre fails to reach the prescribed quota. Thus there is
no stochastic exceptional set to couple or discard.
-/

namespace Five
open FiveEntropy Real Finset Filter
open scoped Classical
noncomputable section

def Typical (C B : ℕ) (w : ℝ) : Prop :=
  ∀ N : ℕ, ∃ n ≥ N,
    (∑ x : Block n, meanPrice C B n x.val) ≤ Fintype.card (Block n) * (w*n)

namespace Book
variable {d M L C B : ℕ}

theorem pressure_pos (h : 5^d < M) : 0 < log (factor d M) := by
  apply log_pos
  rw [factor,lt_div_iff₀ (by positivity),one_mul]
  exact_mod_cast h

theorem quota_choice (d : ℕ) (hB : 0 < B) {g : ℝ} (hg : rate B*d < g) :
    ∃ σ : ℝ, 0 < σ ∧ ∃ N : ℕ, ∀ b ≥ N, log (quota B (d*b)) ≤ (g-σ)*b := by
  let σ := (g-rate B*d)/2
  have hσ : 0 < σ := half_pos (sub_pos.mpr hg)
  obtain ⟨N,hN⟩ := exists_nat_gt (log 2/σ)
  refine ⟨σ,hσ,N,?_⟩
  intro b hb
  have h2 : log 2 ≤ (b:ℝ)*σ :=
    (div_le_iff₀ hσ).mp (hN.le.trans (by exact_mod_cast hb))
  refine (quota_log hB (d*b)).2.trans ?_
  rw [Nat.cast_mul]
  dsimp [σ] at h2 ⊢
  linarith only [h2]

theorem menu_cap (hd : 0 < d) (hC : 77 ≤ C) (hmax : L ≤ C) (hB : 0 < B)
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

theorem underquota {σ : ℝ} {b x : ℕ} (t : Book d M L) (hM : 0 < M)
    (hquota : log (quota B (d*b)) ≤ (log (factor d M)-σ)*b)
    (small : (legalLot t b x).card < quota B (d*b)) (hp : 0 < density t b x) :
    log (density t b x) ≤ -(σ*b) := by
  have h0 := factor_pos d hM
  have h1 : 0 < count t b x := (div_pos_iff_of_pos_right (pow_pos h0 b)).mp hp
  have hs : count t b x ≤ quota B (d*b) := by unfold count; exact_mod_cast small.le
  have hl := (log_le_log h1 hs).trans hquota
  rw [density,log_div h1.ne' (pow_pos h0 b).ne',log_pow]
  linarith only [hl]

theorem expense {σ : ℝ} (hd : 0 < d) (hM : 0 < M) (hC : 77 ≤ C) (hmax : L ≤ C)
    (hB : 0 < B) (t : Book d M L) (b x : ℕ)
    (hquota : log (quota B (d*b)) ≤ (log (factor d M)-σ)*b)
    {z q : ℝ} (hz : 0 ≤ z) (hq : 0 ≤ q)
    (hpay : (C:ℝ)*d ≤ q*σ)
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

theorem typical_with {σ : ℝ} (hσ : 0 < σ) {s H : ℕ} (hd : 0 < d) (hM : 5^d < M)
    (hC : 77 ≤ C) (hmax : L ≤ C) (hB : 0 < B)
    {N₁ : ℕ} (hquota : ∀ b ≥ N₁, log (quota B (d*b)) ≤ (log (factor d M)-σ)*b)
    (hH : 0 < H) (hpay : (C:ℝ)*d ≤ H*σ)
    (A : Batch d M L) (op : Repairs A s H)
    {w : ℝ} (hw : (s:ℝ) < w*d) : Typical C B w := by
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
  have hpay' : (C:ℝ)*d ≤ (H*q)*σ := hpay.trans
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
strictly larger than the base clock per digit. -/
theorem typical_menu {d s : ℕ} (hd : 2 ≤ d) (hs : d ≤ s) (hB : 0 < B)
    (hM : 5^d < (s-2).choose (d-2))
    (hg : rate B*d < log (factor d ((s-2).choose (d-2)))) :
    ∃ C : ℕ, 77 ≤ C ∧ ∀ w : ℝ, (s:ℝ)<w*d → Typical C B w := by
  let C := 77+(s+4*5^d)
  have hC : 77 ≤ C := by unfold C; omega
  have hmax : s+4*5^d ≤ C := by unfold C; omega
  obtain ⟨σ,hσ,N,hq⟩ := quota_choice d hB hg
  obtain ⟨u,hu⟩ := exists_nat_gt ((C:ℝ)*d/σ)
  let H := u + 4*5^d
  have hH : 0 < H := by dsimp [H]; positivity
  have hpay : (C:ℝ)*d ≤ H*σ := by
    apply (div_le_iff₀ hσ).mp
    exact hu.le.trans (by exact_mod_cast (show u ≤ H by unfold H; omega))
  obtain ⟨A,op⟩ := repairs_of_menu hd hs (show 4*5^d ≤ H by unfold H; omega)
  exact ⟨C,hC,fun _ hw => typical_with hσ (by omega) hM hC hmax hB hq hH hpay A op hw⟩

end Book
end
end Five
