import FiveTree.Quota.Expand
import FiveTree.Quota.Growth

/-!
# Many auxiliary words under the exact six-day budget

For every rate strictly below six times log(6/5), the same uniform
lower bound works for all sufficiently large lengths and all residues.
-/

namespace Five
open Real Filter

theorem uniform_means {B : ℕ} (hB : 0 < B) :
    ∃ C : ℕ, 77 ≤ C ∧ ∃ u : ℝ, 0 < u ∧ u < 6 ∧
      ∀ᶠ n : ℕ in atTop, ∀ x : ℕ, meanPrice C B n x ≤ u*n := by
  obtain ⟨s,d,hd,hs,hsix,hcard,hg⟩ := near_mode hB
  obtain ⟨C,hC,typ⟩ := Book.typical_menu hd hs hB hcard hg
  have hd' : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  obtain ⟨u,hu,hu6⟩ := exists_between ((div_lt_iff₀ hd').mpr hsix)
  obtain ⟨w,hw,hwu⟩ := exists_between hu
  have hu0 : 0 < u := lt_of_le_of_lt (by positivity) hu
  let P := trimmed hC hB
  have hno : ¬ P.cofinal u := by
    intro hc
    obtain ⟨a,hua,env⟩ := P.envelope_of_cofinal hc
    have ha := hu0.trans_le hua
    exact P.squeeze ha env
      (trimmed_saving hC hB (hwu.trans_le hua) (typ w ((div_lt_iff₀ hd').mp hw)) env)
      (trimmed_expansion hC hB ha env)
  unfold Price.cofinal at hno
  push Not at hno
  obtain ⟨N,hN⟩ := hno
  exact ⟨C,hC,u,hu0,hu6,eventually_atTop.mpr ⟨N,fun n hn x => (hN n hn trivial () x).le⟩⟩

theorem lower_words {r : ℝ} (hr : r < 6*target) :
    ∀ᶠ n : ℕ in atTop, ∀ x : ℕ, ∃ A : Lot, exp (r*n) ≤ A.card ∧
      ∀ w ∈ A, w.length = n ∧ clk w ≤ 6*n ∧ Legal w x := by
  obtain ⟨B,hB,hbr⟩ := rate_large hr
  obtain ⟨C,hC,u,hu,hu6,h⟩ := uniform_means hB
  let p := (6-u)/6
  have hp : 0 < p := div_pos (sub_pos.mpr hu6) (by norm_num)
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const (sub_pos.mpr hbr)
  filter_upwards [eventually_gt_atTop 0,h,ht.eventually (eventually_ge_atTop (-log p))]
    with n hn hf hh
  intro x
  obtain ⟨F,hF,hw⟩ := retained_of_mean hC hB hn hu hu6 (hf x)
  refine ⟨F,?_ ,fun w hw' => ?_⟩
  · refine le_trans ?_ ((mul_le_mul_of_nonneg_right (quota_lb B n) hp.le).trans hF)
    change -log p ≤ n*(rate B-r) at hh
    rw [← exp_log hp, ←exp_add, exp_le_exp]
    linarith only [hh]
  · obtain ⟨hl,hs,hx⟩ := hw w hw'
    exact ⟨hl,by exact_mod_cast hs,hx⟩

end Five
