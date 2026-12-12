import ExtremeStopping.Intervals.Supply
import ExtremeStopping.Quota.Mean

/-!
# From low mean clocks to a uniform exponential reserve
At any nonzero length, trimming at v*n retains a fraction at least
(v-u)/v of a lot of mean at most u*n. Only a fixed factor is lost.
-/

namespace Extreme
open Real Filter Finset
open scoped Classical

/-- A finite estimate, with the fraction independent of the target and length. -/
theorem retained_of_mean {C B n x : ℕ} (hC : 11 ≤ C) (hB : 0 < B) (hn : 0 < n)
    {u v : ℝ} (hu : 0 < u) (hv : u < v) (h : meanPrice C B n x ≤ u*n) :
    ∃ F : Lot, (quota B n : ℝ) * ((v-u)/v) ≤ (F.card : ℝ) ∧
      ∀ w ∈ F, w.length = n ∧ (clk w : ℝ) ≤ v*n ∧ Legal w x := by
  let A := bestLot C B n x
  let P := fun w : Word => (clk w : ℝ) ≤ v*n
  let F := A.filter P
  have hs : (∑ _w ∈ A, v*(n : ℝ)) ≤
      ∑ w ∈ A, ((if P w then v*n else 0) + (clk w : ℝ)) := by
    apply sum_le_sum
    intro w _
    by_cases hw : P w
    · rw [if_pos hw]
      exact le_add_of_nonneg_right (Nat.cast_nonneg _)
    · rw [if_neg hw,zero_add]
      exact le_of_not_ge hw
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul] at hs
  change (A.card : ℝ)*(v*n) ≤ (F.card : ℝ)*(v*n) + ∑ w ∈ A, (clk w : ℝ) at hs
  rw [show A.card = quota B n from bestLot_card hC hB n x, ← quota_mul_meanPrice] at hs
  refine ⟨F, ?_, ?_⟩
  · rw [← mul_div_assoc, div_le_iff₀ (hu.trans hv)]
    apply (mul_le_mul_iff_left₀ (show (0:ℝ)<n by exact_mod_cast hn)).mp
    linarith only [hs, mul_le_mul_of_nonneg_left h (quota_pos_real B n).le]
  · intro w hw
    obtain ⟨ha,hp⟩ := mem_filter.mp hw
    obtain ⟨hl,_,hx⟩ := bestLot_cheap hC hB ha
    exact ⟨hl,hp,hx⟩

/-- Any fixed positive fraction of the quota still suffices, at the explicit
rate log(2)/(2B). -/
theorem eventual_quota_fraction {B : ℕ} (hB : 0 < B) {p : ℝ} (hp : 0 < p) :
    ∀ᶠ n : ℕ in atTop, exp ((log 2 / B / 2) * n) ≤ (quota B n : ℝ) * p := by
  have hb : (0 : ℝ) < B := by exact_mod_cast hB
  have hl := log_pos (by norm_num : (1:ℝ) < 2)
  have hr : 0 < log 2 / B / 2 := by positivity
  have ht := (tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_mul_const hr
  filter_upwards [ht.eventually (eventually_ge_atTop (-log p))] with n hn
  change -log p ≤ n * (log 2 / B / 2) at hn
  apply (log_le_log_iff (exp_pos _) (mul_pos (quota_pos_real B n) hp)).mp
  rw [log_exp, log_mul (quota_pos_real B n).ne' hp.ne']
  have hq := (quota_log hB n).1
  rw [div_mul_eq_mul_div,mul_comm (n:ℝ) (log 2),← div_mul_eq_mul_div] at hq
  linarith only [hn,hq]

/-- Only a common unbounded subsequence of lengths is needed. -/
theorem reserve_of_frequent_mean {C B : ℕ} (hC : 11 ≤ C) (hB : 0 < B)
    {u v : ℝ} (hu : 0 < u) (hv : u < v)
    (h : ∃ᶠ n : ℕ in atTop, ∀ x : ℕ, meanPrice C B n x ≤ u*n) : Reserve v := by
  have hb : (0 : ℝ) < B := by exact_mod_cast hB
  have hl := log_pos (by norm_num : (1:ℝ) < 2)
  have hp := div_pos (sub_pos.mpr hv) (hu.trans hv)
  refine ⟨log 2 / B / 2, by positivity, ?_⟩
  refine (h.and_eventually ((eventually_gt_atTop 0).and
    (eventual_quota_fraction hB hp))).mono ?_
  rintro n ⟨hm,hn,hq⟩ x
  obtain ⟨F,hF,hgood⟩ := retained_of_mean hC hB hn hu hv (hm x)
  exact ⟨F, hq.trans hF, hgood⟩

theorem reserve_of_mean {C B : ℕ} (hC : 11 ≤ C) (hB : 0 < B)
    {u v : ℝ} (hu : 0 < u) (hv : u < v)
    (h : ∀ᶠ n : ℕ in atTop, ∀ x : ℕ, meanPrice C B n x ≤ u*n) : Reserve v :=
  reserve_of_frequent_mean hC hB hu hv h.frequently

/-- A single intermediate slope suffices at each fixed menu. -/
theorem reserved_many_of_menu {s d C B : ℕ} (hd : 0 < d)
    (hC : 11 ≤ C) (hB : 0 < B) {u v : ℝ}
    (hsu : (s : ℝ) < u*d) (huv : u < v)
    (h : ∀ᶠ n : ℕ in atTop, ∀ x : ℕ, meanPrice C B n x ≤ u*n) : Reserve v := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hu : 0 < u := (mul_pos_iff_of_pos_right hd').mp
    ((Nat.cast_nonneg s).trans_lt hsu)
  exact reserve_of_mean hC hB hu huv h

/-- Caps and quotas may depend on the menu and the slack in the mean bound. -/
theorem uniform_menu_of_means
    (h : ∀ s d : ℕ, 2 ≤ d → d ≤ s → 3^d < (s-2).choose (d-2) →
      ∀ u : ℝ, (s : ℝ) < u*d → ∃ C B : ℕ, 11 ≤ C ∧ 0 < B ∧
        ∀ᶠ n : ℕ in atTop, ∀ x : ℕ, meanPrice C B n x ≤ u*n) :
    UniformMenuTheorem := by
  intro s d hd hs hcard v hsv
  have hd0 : 0 < d := by omega
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd0
  obtain ⟨u, hsu, huv⟩ := exists_between ((div_lt_iff₀ hd').mpr hsv)
  have hu := (div_lt_iff₀ hd').mp hsu
  obtain ⟨C,B,hC,hB,hm⟩ := h s d hd hs hcard u hu
  exact reserved_many_of_menu hd0 hC hB hu huv hm

end Extreme
